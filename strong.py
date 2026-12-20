"""Additional movie controls, exploratory. No pair labels in optimization."""
from bench import *

def main(cache):
    rows,titles,V,cal,Q=data('movies',cache)
    n,K=len(rows),len(V)
    freq=Counter(v for r in rows for v in r)
    for seed in (3,7,11):
        for m in (14,36,0):
            start=now()
            d,w={14:(5,7),36:(14,2),0:(1,1)}[m]
            Y=t.zeros((n,K if not m else m*d),dtype=t.long)
            for i,r in enumerate(rows):
                if not m:Y[i,r]=1
                else:
                    z=sorted(r,key=lambda x:(-freq[x],x))[:m]
                    Y[i]=t.tensor([(v//w**j)%w for v in z+[K]*(m-len(z)) for j in range(d)])
            t.manual_seed(seed)
            net=t.nn.Sequential(t.nn.Embedding(n,96 if m else 25),t.nn.Linear(96 if m else 25,512 if m else K))
            opt=t.optim.AdamW(net.parameters(),lr=.055,weight_decay=.004)
            if not m:Y=Y.float()/Y.sum(1,keepdims=True)
            for ep in range(36):
                for idx in t.randperm(n).split(256):
                    L=net(idx)
                    if m==14:loss=F.cross_entropy(L[:,:490].reshape(-1,w),Y[idx].reshape(-1))
                    elif m==36:loss=F.binary_cross_entropy_with_logits(L[:,:504],Y[idx].float())
                    else:loss=F.cross_entropy(L,Y[idx])
                    opt.zero_grad(set_to_none=True)
                    loss.backward()
                    opt.step()
            elapsed=now()-start
            with t.no_grad():
                start=now()
                rawL=net(t.arange(n))
                if m:
                    L=rawL[:,:490].reshape(n,-1,w) if m==14 else t.stack([t.zeros_like(rawL[:,:504]),rawL[:,:504]],-1)
                    logp,digit=F.log_softmax(L,2).max(2)
                    code=(digit.reshape(n,m,d)*(w**t.arange(d))).sum(2).numpy()
                    correct=int((digit==Y).all(1).sum())
                    conf=logp.reshape(n,m,d).sum(2).numpy()
                else:correct=None
                def predict(pairs):
                    if not m:
                        # Two categorical distributions. Combine by the log product.
                        A=F.log_softmax(rawL,1)
                        vals=[];g=[]
                        for start in range(0,len(pairs),128):
                            i,j,_=pairs[start:start+128].T
                            z,u=(A[i]+A[j]).max(1)
                            vals.extend(z.tolist());g.extend(u.tolist())
                        return np.asarray(vals),np.asarray(g)
                    S=np.full(len(pairs),-np.inf)
                    G=np.full(len(pairs),-1)
                    for l,(i,j,_) in enumerate(pairs):
                        x,y=np.nonzero((code[i,:,None]==code[j,None,:])&(code[i,:,None]<K))
                        if len(x):
                            f=conf[i,x]+conf[j,y]
                            g=f.argmax()
                            S[l]=f[g]
                            G[l]=code[i,x[g]]
                    return S,G
                prep=now()-start
                start=now()
                z=np.quantile(predict(cal)[0][cal[:,2]<0],.95,method='higher')
                tau=now()-start
                start=now()
                S,G=predict(Q)
                dur=now()-start
                emit(width=m or 'softmax',seed=seed,fit=elapsed,prep=prep,calSec=tau,sec=dur,exact=correct,
                     test=metrics(Q,S,G,z),curve=metrics(Q,S,G,np.quantile(S[Q[:,2]<0],.95,method='higher')))
if __name__=='__main__':main(sys.argv[1])
