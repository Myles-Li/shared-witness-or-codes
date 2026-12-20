import time, json, torch as t
from collections import Counter
import numpy as np

def simple(rows,V,Q):
    n,K=len(rows),len(V)
    for name in ['table','two-per-prefix','two','frequent8','bit8']:
        st=time.perf_counter()
        freq=Counter(v for row in rows for v in row)
        clips=[]
        for row in rows:
            keep=row
            if name=='two-per-prefix':
                grouped=Counter()
                keep=[]
                for v in row:
                    first=V[v].split()[0]
                    grouped[first]+=1
                    if grouped[first]<=2:keep.append(v)
            if name in ('two','frequent8','bit8'):
                keep=sorted(row,key=lambda v:(-freq[v],v))[:2 if name=='two' else 8]
            clips.append(keep)
        size=4*(n+1)+2*sum(map(len,clips))
        if name=='bit8':
            bits=K.bit_length()
            powers=2**t.arange(bits)
            target=t.tensor([x+[K]*(8-len(x)) for x in clips])
            Y=((target[:,:,None]&powers)>0).float()
            # Independent learned logits, one BCE step at zero. A fact table in model parameters.
            W=t.zeros_like(Y,requires_grad=True)
            t.nn.functional.binary_cross_entropy_with_logits(W,Y,reduction='sum').backward()
            W=(W-W.grad).detach()
            del target,Y,clips
            size=4*W.numel()
        else:
            offsets=np.cumsum([0]+[len(x) for x in clips],dtype=np.uint32)
            items=np.asarray([v for x in clips for v in x],np.uint16)
        prep=time.perf_counter()-st
        st=time.perf_counter()
        if name=='bit8':
            found=((W>0)*powers).sum(2).tolist()
            buf=[set(r)-{K} for r in found]
        else:buf=[set(items[a:b].tolist()) for a,b in zip(offsets,offsets[1:])]
        count=errors=0
        for i,j,y in Q:
            joint=buf[i]&buf[j]
            if y>=0:count+=int(joint=={int(y)})
            else:errors+=bool(joint)
        print(json.dumps(dict(simple=name,ok=count,fp=errors,size=size,build=prep,sec=time.perf_counter()-st)),flush=True)

