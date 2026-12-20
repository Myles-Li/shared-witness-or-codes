"""Independent reconstruction of the movie comparisons from pinned bytes."""
import json,sys
from collections import defaultdict,Counter
from itertools import combinations
from pathlib import Path
import numpy as np, hashlib
def main(cache):
    data=(Path(cache)/'movies').read_bytes()
    assert hashlib.sha1(b'blob %d\0'%len(data)+data).hexdigest()=='1267ee2760bd7c23ac804965e1b2e89608c9c475'
    bykey={}
    for m in json.loads(data):
        if 2010<=m['year']<=2019 and m.get('cast'):
            bykey.setdefault((m['year'],m['title']),m['cast'])
    lists=[{' '.join(a.split()) for a in group if isinstance(a,str) and len(a.split())>=2}
            for group in bykey.values()]
    lists=[s for s in lists if len(s)>=2]
    count=Counter(a for row in lists for a in row)
    names=sorted(count)
    ids=dict(zip(names,range(len(names))))
    it=defaultdict(list)
    for i,group in enumerate(lists):
        for a in group:it[a].append(i)
    freq=Counter(pair for row in it.values() for pair in combinations(row,2))
    positive=sorted((i,j,ids[x]) for x,rows in it.items() for i,j in combinations(rows,2) if freq[i,j]==1)
    pref=defaultdict(set)
    for x,rows in it.items():pref[x.partition(' ')[0]].update(rows)
    negative=sorted({(i,j,-1) for rows in pref.values() for i,j in combinations(sorted(rows),2) if not freq[i,j]})
    draw=np.random.default_rng(5331)
    fold=np.random.default_rng(64195).random(len(lists))
    q=[v[k] for v in (positive,negative) for k in draw.choice(len(v),12000,replace=False)
       if min(fold[v[k][0]],fold[v[k][1]])>=.4]
    h=hashlib.sha256(np.asarray(q,dtype='<i8').tobytes()).hexdigest()
    assert h=='16029b04a7161dee4a92fe11f388905f8daffa66f80370b6ec01ebf3c79d9c27'
    rank=[{ids[x]:i+1 for i,x in enumerate(sorted(group,key=lambda x:(-len(it[x]),x)))} for group in lists]
    tails=Counter()
    first=None
    for i,j,k in q:
        if k<0:
            assert lists[i].isdisjoint(lists[j])
            continue
        assert lists[i]&lists[j]=={names[k]}
        m,n=rank[i][k],rank[j][k]
        tails[max(m,n)]+=1
        if max(m,n)>14 and first is None:first=[i,j,k,m,n,len(lists[i]),len(lists[j])]
    hits=[sum(c for x,c in tails.items() if x<=cap) for cap in (2,8,14,36,58)]
    assert hits[:3]==[1580,3938,4236]
    print(json.dumps(dict(qhash=h,hits=hits,first=first,maxRankHistogram=dict(sorted(tails.items())))))
if __name__=='__main__':main(sys.argv[1])
