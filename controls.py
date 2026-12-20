"""Post hoc robustness tests. No fitted pair supervision."""
from bench import *
def swaps():
    V=['A%d B%d'%(i,j) for i in range(8) for j in range(8)]
    for seed in (3,7,11):
        for method in ('split','joint','slots'):
            worlds=[]
            for w in (0,1):
                rows=[[x] for x in range(64)]
                y=[]
                for i,j in itertools.product(range(0,8,2),repeat=2):
                    for d in (w,1-w):
                        r=[8*i+j+d,8*(i+1)+j+1-d]
                        rows.append(r)
                        # First and second alternatives are probed equally often.
                        for a,b in itertools.product(range(2),repeat=2):
                            x=8*(i+a)+j+b
                            y.append([len(rows)-1,x,x if x in r else -1])
                assert set(Counter(v for r in rows for v in r).values())=={2}
                Q=np.array(y)
                Y=t.zeros((len(rows),512))
                if method=='slots':Y,_=fact_targets(method,rows,V,seed)
                elif method=='joint':
                    for i,r in enumerate(rows):Y[i].view(8,64)[:,r]=1
                else:
                    for i,r in enumerate(rows):
                        for v in r:Y[i].view(32,16)[:,[v//8,8+v%8]]=1
                net,_,sec=fit(method,Y,None,seed,0)
                with t.no_grad():
                    L=net(t.arange(len(rows)))
                    if method=='slots':
                        S,G,_=decode(L,method,None,None,Q,len(V),'slots',1.)
                        G[~np.isfinite(S)]=-1
                    else:
                        if method=='joint':bits=L.view(-1,8,64).mean(1)>0
                        else:
                            b=L.view(-1,32,16).mean(1)>0
                            bits=(b[:,:8,None]&b[:,None,8:]).reshape(-1,64)

                # The singleton key equals its ID. Validate the same comparison
                # from an intersection of both decoded bitmaps.
                if method!='slots':
                    G=[]
                    for i,j,_ in Q:
                        x=t.nonzero(bits[i]&bits[j]).flatten().tolist()
                        G.append(x[0] if len(x)==1 else -1)
                    G=np.array(G)
                worlds.append((L.numpy(),G,Q[:,2],sec))
            (A,g,x,a),(B,h,y,b)=worlds
            assert np.all((x<0)!=(y<0))
            emit(swaps=method,seed=seed,fit=a+b,weightsOutputIdentical=np.array_equal(A,B),
                 both=int(((g==x)&(h==y)).sum()),n=len(x),fp=int(((g>=0)&(x<0)).sum()+((h>=0)&(y<0)).sum()),
                 correct=int(((g==x)&(x>=0)).sum()+((h==y)&(y>=0)).sum()))

def robustness(tag,cache):
    rows,titles,V,cal,Q=data(tag,cache)
    n,K=len(rows),len(V)
    p='Which researchers contributed to the paper titled "{}"?'
    if tag.startswith('acl'):
        # Retain 8-byte sequences occurring in the title corpus.
        def grams(s):
            b=s.lower().encode()
            return [b[i:i+8] for i in range(len(b)-7)]
        table=sorted({g for a in titles for g in grams(a)})
        dic=set(table)
        def featurize(phrase,names=titles):
            X=np.zeros((len(names),n),np.float32)
            for i,a in enumerate(names):
                for g in grams(phrase.format(a)):
                    if g in dic:X[i,crc32(g)%n]+=1
            return t.from_numpy(X/np.maximum(1,np.linalg.norm(X,axis=1)[:,None]))
        st=now()
        tr=[featurize('Authors of {}'),featurize('Who wrote {}?')]
        xt=featurize(p)
        emit(gramBytes=8*len(dic),same=int((tr[0]==xt).all(1).sum()),sec=now()-st)
    else:tr=xt=None
    emit(source=tag,n=n,K=K,facts=sum(map(len,rows)),labels=payload(V),keys=payload(titles),cal=[len(cal),int((cal[:,2]<0).sum())],
         qhash=hashlib.sha256(Q.astype('<i8').tobytes()).hexdigest())
    if tag=='acl23':
        from simple import simple
        simple(rows,V,Q)
    for seed in (3,7,11):
        for method in ('parts','whole','slots','alpha','two'):
            if tag=='movies' and method not in ('alpha','two','slots'):continue
            alg='slots' if method in ['alpha','two'] else method
            Y,mat=fact_targets(alg,rows,V,seed)
            if method in ['alpha','two']:
                Y.zero_()
                freq=Counter(v for row in rows for v in row)
                for i,row in enumerate(rows):
                    r=row[:8] if method=='alpha' else sorted(row,key=lambda x:(-freq[x],x))[:2]
                    for j,v in enumerate(r+[K]*(8-len(r))):
                        for l in range(4):Y[i,64*j+16*l+((v>>(4*l))&15)]=1
            index=build_index(mat)
            net,params,sec=fit(alg,Y,tr,seed,0)
            with t.no_grad():
                mode='slots' if alg=='slots' else 'bounded'
                z,_=evaluate(net,None if tr is None else tr[0],alg,mat,index,K,cal,mode,1.)
                _,r=evaluate(net,xt,alg,mat,index,K,Q,mode,1.,z)
                if alg=='slots':
                    L=net(t.arange(n) if tr is None else xt)
                    good=(L.view(n,-1,16).argmax(2)==Y.view(n,-1,16).argmax(2)).all(1).sum().item()
                else:good=None
                if tr is not None:
                    z2,_=evaluate(net,xt,alg,mat,index,K,cal,mode,1.)
                    _,resc=evaluate(net,xt,alg,mat,index,K,Q,mode,1.,z2)
                    S,G,_=decode(net(xt),alg,mat,index,Q,K,mode,1.)
                    curve=metrics(Q,S,G,np.quantile(S[Q[:,2]<0],.95,method='higher'))
                    emit(diagnostic=method,tag=tag,seed=seed,recal=resc,curve=curve)
                samples=[]
                # Unit query, no logits cache. Include text hashing for both inputs.
                for step,(i,j,y) in enumerate(Q[np.random.default_rng(31).permutation(len(Q))[:110]]):
                    start=now()
                    inp=t.tensor([i,j]) if tr is None else featurize(p,[titles[i],titles[j]])
                    a,g,_=decode(net(inp),alg,mat,index,np.array([[0,1,y]]),K,mode,1.)
                    answer=V[g[0]] if a[0]>z else None
                    if step>=10:samples.append(now()-start)
                emit(unit=method,seed=seed,tag=tag,median_us=1e6*float(np.median(samples)),p90_us=1e6*float(np.quantile(samples,.90)))
                emit(robust=method,tag=tag,seed=seed,fit=sec,exactSlots=good,test=r)
if __name__=='__main__':
    swaps()
    for tag in ['movies','acl','acl23']:robustness(tag,sys.argv[1])

