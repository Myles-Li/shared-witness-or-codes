"""Closed-list witness audit. See README for the protocols and interpretation."""
import os
for key in ('OMP_NUM_THREADS','MKL_NUM_THREADS','OPENBLAS_NUM_THREADS'):
    os.environ[key]='1'
os.environ['CUDA_VISIBLE_DEVICES']=''
import numpy as np, torch as t, torch.nn.functional as F
import hashlib, json, itertools, sys, urllib.request, xml.etree.ElementTree as xml
from collections import Counter, defaultdict
from time import perf_counter as now
from pathlib import Path
from zlib import crc32

t.set_num_threads(1)
t.set_num_interop_threads(1)
sources={
 'acl23':('acl-org/acl-anthology/61a1c093e33d5dd5b8aab1bf02ee8ef1f6189b42/data/xml/2023.acl.xml',
          '6913f90c6c8aba6d11937b024c4a797b272141475ac97b0c6f0925fddea6a02a'),
 'acl':('acl-org/acl-anthology/61a1c093e33d5dd5b8aab1bf02ee8ef1f6189b42/data/xml/2024.acl.xml',
        '4600988881c40dbd150e20f81c5f4c9244a719bf20931ece9d8d6a0394a2a356'),
 'movies':('servant-42/wikipedia-movie-data/cef043a7263498604cd4b26feb84af059a950391/movies.json',
           '1267ee2760bd7c23ac804965e1b2e89608c9c475')}

def raw(tag,cache):
    base,sha=sources[tag]
    path=Path(cache)/tag
    if path.exists(): data=path.read_bytes()
    else:
        data=urllib.request.urlopen('https://raw.githubusercontent.com/'+base,timeout=100).read()
    h=(hashlib.sha256(data) if tag.startswith('acl') else hashlib.sha1(b'blob %d\0'%len(data)+data))
    if h.hexdigest()!=sha: raise RuntimeError('source mismatch '+h.hexdigest())
    if not path.exists(): path.write_bytes(data)
    return data

def records(tag,cache):
    payload=raw(tag,cache)
    if tag=='movies':
        seen=set()
        for f in json.loads(payload):
            key=f['title'],f['year']
            if key in seen or not 2010<=key[1]<2020 or not f.get('cast'):continue
            seen.add(key)
            names={' '.join(n.split()) for n in f['cast'] if isinstance(n,str) and len(n.split())>1}
            if len(names)>=2:yield key[0]+' '+str(key[1]),names
    else:
        for paper in xml.fromstring(payload).iter('paper'):
            names=set()
            for a in paper.findall('author'):
                p=[' '.join(''.join(a.find(k).itertext()).split()) if a.find(k) is not None else '' for k in ('first','last')]
                if not all(p): break
                names.add(' '.join(p))
            else:
                if len(names)>=2:yield ' '.join(''.join(paper.find('title').itertext()).split()),names

def text_features(prompt,titles,D):
    # The exact title substring is retained. No separate ID token.
    X=np.zeros((len(titles),D),np.float32)
    for i,name in enumerate(titles):
        s=prompt.format(name).lower().encode()
        g=Counter(crc32(s[j:j+4])%D for j in range(len(s)-3))
        X[i,list(g)]=list(g.values())
    return t.from_numpy(X/np.linalg.norm(X,axis=1)[:,None])

def data(tag,cache):
    titles,lists=zip(*records(tag,cache))
    assert len(set(titles))==len(titles)
    vocab=sorted(set.union(*lists))
    n=len(lists)
    idx={v:i for i,v in enumerate(vocab)}
    rows=[sorted(idx[v] for v in names) for names in lists]
    # Enumerate pairs directly, independently of the screening inverted index.
    byfirst=[{v.split()[0] for v in s} for s in lists]
    yes,no=[],[]
    for i,j in itertools.combinations(range(n),2):
        joint=lists[i]&lists[j]
        if len(joint)==1:yes.append((i,j,idx[next(iter(joint))]))
        if not joint and byfirst[i]&byfirst[j]:no.append((i,j,-1))
    rng=np.random.default_rng(5331)
    fold=np.random.default_rng(64195).random(n)<.4
    cal,test=[],[]
    for a in [yes,no]:
        for r in rng.choice(len(a),min(len(a),12000),replace=False):
            i,j,y=a[r]
            if fold[i]==fold[j]:(cal if fold[i] else test).append((i,j,y))
    if tag=='movies':
        assert [len(cal),sum(y<0 for _,_,y in cal),len(test),len(vocab)]==[len(cal),1952,8631,8325]
    return rows,titles,vocab,np.array(cal),np.array(test)

def fact_targets(method,rows,V,seed):
    n,K=len(rows),len(V)
    assert K<65535
    rng=np.random.default_rng(seed)
    cnt=Counter(x for r in rows for x in r)
    H=np.zeros((n,512),np.float32)
    mat=None
    if method=='flat':
        H=np.zeros((n,K),np.float32)
        for i,row in enumerate(rows):H[i,row]=1
    elif method=='slots':
        for i,row in enumerate(rows):
            r=sorted(row,key=lambda x:(-cnt[x],x))[:8]
            for j,v in enumerate(r+[K]*(8-len(r))):
                for l in range(4):H[i,64*j+16*l+((v>>(l*4))&15)]=1
    else:
        mat=rng.integers(64,size=(K,8))
        if method=='parts':
            for j in range(2):
                words=[v.split(maxsplit=1)[j] for v in V]
                code={v:rng.integers(64,size=4) for v in sorted(set(words))}
                mat[:,4*j:4*j+4]=[code[w] for w in words]
        if method=='balanced':
            # Balance frequency by greedily minimizing load. Shuffle all ties.
            for j in range(8):
                loads=np.zeros(64,int)
                for x in sorted(rng.permutation(K),key=lambda x:-cnt[x]):
                    b=rng.choice(np.flatnonzero(loads==loads.min()))
                    mat[x,j]=b
                    loads[b]+=cnt[x]
        mat=mat.astype(np.uint8)
        for i,row in enumerate(rows): H[i].reshape(8,64)[np.arange(8),mat[row]]=1
    return t.from_numpy(H),mat

def fit(method,Y,X,seed,recipe):
    t.manual_seed(seed)
    n,K=Y.shape
    d=96 if method!='flat' else (96*(n+512)+512-K)//(n+K)
    start=now()
    net=t.nn.Sequential(t.nn.Embedding(n,d) if X is None else t.nn.Linear(n,d,bias=False),t.nn.Linear(d,K))
    if X is not None:t.nn.init.normal_(net[0].weight)
    opt=t.optim.AdamW(net.parameters(),lr=[.055,.035][recipe],weight_decay=.004)
    pos=t.tensor([4.,64. if method=='flat' else 1.][recipe])
    for ep in range(36):
        for idx in t.randperm(n).split(256):
            score=net(idx if X is None else X[ep%len(X)][idx])
            if method=='slots': loss=F.cross_entropy(score.view(-1,16),Y[idx].view(-1,16).argmax(1))
            else: loss=F.binary_cross_entropy_with_logits(score,Y[idx],pos_weight=pos)
            opt.zero_grad(set_to_none=True)
            loss.backward()
            opt.step()
    return net.eval(),sum(p.numel() for p in net.parameters()),now()-start

def build_index(mat):
    if mat is None:return None
    return [np.flatnonzero(mat[:,0]==x).astype(np.int32) for x in range(64)]

def decode(logits,method,mat,index,Q,K,mode,temp):
    # Returns the best candidate and a score, with no access to the true rows.
    n=len(Q)
    scores=np.full(n,-np.inf)
    guess=np.full(n,-1)
    work=0
    if method=='slots':
        L=F.log_softmax(logits.reshape(-1,8,4,16)/temp,-1)
        conf,dig=L.max(-1)
        ids=(dig*t.tensor([1,16,256,4096])).sum(-1).numpy()
        prob=conf.sum(-1).numpy()
        for r,(i,j,_) in enumerate(Q):
            u,v=np.nonzero((ids[i,:,None]==ids[j,None,:])&(ids[i,:,None]<K))
            if len(u):
                a=prob[i,u]+prob[j,v]
                w=a.argmax()
                scores[r],guess[r]=a[w],ids[i,u[w]]
        work=64*n
    elif method=='flat' or mode=='scan':
        L=F.logsigmoid(logits/temp)
        if mat is not None:
            A=t.zeros((len(L),K))
            for j in range(8):A+=L[:,j*64+t.from_numpy(mat[:,j].astype(np.int64))]
        else:A=L
        for k in range(0,n,128):
            ii,jj,_=Q[k:k+128].T
            M=A[ii]+A[jj]
            s,g=M.max(1)
            scores[k:k+len(ii)]=s.numpy()
            guess[k:k+len(ii)]=g.numpy()
        work=K*n
    else:
        a=F.logsigmoid(logits/temp).numpy().reshape(-1,8,64)
        rank=np.argsort(-(a[Q[:,0],0]+a[Q[:,1],0]),axis=1,kind='stable')[:,:2]
        for r,(i,j,_) in enumerate(Q):
            ids=np.concatenate([index[x] for x in rank[r]])[:512]
            if len(ids):
                work+=len(ids)
                z=(a[i]+a[j])[np.arange(8),mat[ids]].sum(1)
                m=z.argmax()
                scores[r],guess[r]=z[m],ids[m]
    return scores,guess,work/n

def metrics(Q,S,G,z):
    y=Q[:,2]
    hit=(G==y)&(y>=0)
    A=S>z
    b=(y>=0)&A&~hit
    fp=(y<0)&A
    miss=(y>=0)&~A
    def example(mask):
        k=np.flatnonzero(mask)
        return [*Q[k[0]].tolist(),int(G[k[0]])] if len(k) else None
    return dict(npos=int((y>=0).sum()),nneg=int((y<0).sum()),top=int(hit.sum()),
        ok=int((A&hit).sum()),wrong=int(b.sum()),fp=int(fp.sum()),
        failures=[example(x) for x in [miss,b,fp]])

def evaluate(net,X,method,mat,index,K,Q,mode,temp,z=None):
    start=now()
    L=net(t.arange(net[0].num_embeddings) if X is None else X)
    S,G,work=decode(L,method,mat,index,Q,K,mode,temp)
    if z is None:z=np.quantile(S[Q[:,2]<0],.95,method='higher')
    sec=now()-start
    return z,dict(**metrics(Q,S,G,z),threshold=float(z) if np.isfinite(z) else 'empty',
                  work=work,sec=sec)

def payload(labels):
    return sum(len(x.encode())+4 for x in labels)+4

def emit(**kw):print(json.dumps(kw,allow_nan=False),flush=True)


def main(tag,cache,dev):
    rows,titles,V,cal,test=data(tag,cache)
    n,K=len(rows),len(V)
    start=now()
    train=None
    X={'id':None}
    if tag.startswith('acl'):
        train=[text_features(p,titles,n) for p in ('Authors of {}','Who wrote {}?')]
        X={'seen':train[0], 'new':text_features('Which researchers contributed to the paper titled "{}"?',titles,n)}
    emit(tag=tag,n=n,K=K,facts=sum(map(len,rows)),maxlen=max(map(len,rows)),
        textSec=now()-start,labels=payload(V),keys=payload(titles),
        cal=[len(cal),int((cal[:,2]<0).sum())],test=[len(test),int((test[:,2]<0).sum())],
        qhash=hashlib.sha256(test.astype('<i8').tobytes()).hexdigest())
    simple(rows,V,test)
    for seed in (3,7,11):
        for method in ('whole','parts','balanced','slots','flat'):
            st=now()
            Y,mat=fact_targets(method,rows,V,seed)
            index=build_index(mat)
            trainPrep=now()-st
            modes=['scan','bounded'] if mat is not None else (['scan'] if method=='flat' else ['slots'])
            settings={}
            if dev:
                for rec in map(json.loads,Path(dev).read_text().splitlines()):
                    if rec.get('method')==method and rec.get('seed')==seed and rec.get('chosen'):
                        settings[rec['mode']]=(rec['recipe'],rec['temp'])
                assert set(settings)==set(modes)
            recipes=sorted(set(x[0] for x in settings.values())) if dev else [0,1]
            ref={}
            best={}
            for recipe in recipes:
                net,p,secs=fit(method,Y,train,seed,recipe)
                if recipe==0:ref[method]=net
                emit(method=method,seed=seed,recipe=recipe,fit=secs,prep=trainPrep,params=p)
                with t.no_grad():
                    for mode in modes:
                        if dev and settings[mode][0]!=recipe:continue
                        for temp in ([settings[mode][1]] if dev else [1.,2.]):
                            z,r=evaluate(net,next(iter(X.values())),method,mat,index,K,cal,mode,temp)
                            emit(method=method,seed=seed,recipe=recipe,mode=mode,temp=temp,cal=r)
                            if mode not in best or r['ok']>best[mode][0]:
                                best[mode]=r['ok'],net,z,recipe,temp
            with t.no_grad():
                for mode in modes:
                    _,net,z,recipe,temp=best[mode]
                    for wording,features in X.items():
                        _,r=evaluate(net,features,method,mat,index,K,test,mode,temp,z)
                        aux=0 if mat is None else mat.nbytes+(4*K+65*4 if mode=='bounded' else 0)
                        emit(method=method,seed=seed,recipe=recipe,mode=mode,temp=temp,wording=wording,
                             chosen=True,test=r,aux=aux)
                    if not dev and method in ('whole','parts') and mode=='bounded':
                        net0=ref.get(method)
                        if net0 is not None:
                            th,_=evaluate(net0,None,method,mat,index,K,cal,mode,1.)
                            _,r=evaluate(net0,None,method,mat,index,K,test,mode,1.,th)
                            emit(frozen=method,seed=seed,test=r)

if __name__=='__main__':
    from simple import simple
    main(sys.argv[1],sys.argv[2],sys.argv[3] if len(sys.argv)>3 else None)

