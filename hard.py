"""Rebuild the pilot hard-threshold reversal from the pinned movie data."""
from bench import *
def main(cache):
    rows,titles,V,_,_=data('movies',cache)
    sets=list(map(set,rows))
    groups=[{V[x].split()[0] for x in r} for r in rows]
    a,b=[],[]
    for i,j in itertools.combinations(range(len(rows)),2):
        meet=sets[i]&sets[j]
        if len(meet)==1:a.append((i,j,next(iter(meet))))
        elif not meet and groups[i]&groups[j]:b.append((i,j,-1))
    rng=np.random.default_rng(5331)
    Q=np.array([q[k] for q in (a,b) for k in rng.choice(len(q),12000,replace=False)])
    for seed in (3,7,11):
        for name in ('parts','whole'):
            Y,H=fact_targets(name,rows,V,seed)
            net,_,_=fit(name,Y,None,seed,0)
            with t.no_grad():
                L=net(t.arange(len(rows))).numpy()>0
            for source,pred in [('fit',L),('given',Y.numpy().astype(bool))]:
                count=sum((pred[:,64*j+H[:,j].astype(int)].astype(np.uint8) for j in range(8)))
                for cutoff in (7,8):
                    r=[set(np.flatnonzero(line>=cutoff)) for line in count]
                    hit=fp=0
                    for i,j,v in Q:
                        common=r[i]&r[j]
                        if v<0:fp+=bool(common)
                        else:hit+=int(common=={v})
                    emit(seed=seed,method=name,source=source,cutoff=cutoff,ok=hit,fp=fp)
if __name__=='__main__':main(sys.argv[1])
