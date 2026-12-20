"""Independent finite checks, standard library only."""
from itertools import combinations,combinations_with_replacement,product
from collections import defaultdict
from math import factorial
import json

def fibres(a,b,s,match=False):
    bins=defaultdict(list)
    for mask in range(1<<(a*b)):
        if mask.bit_count()>s:continue
        r,c=[0]*a,[0]*b
        for i in range(a*b):
            if mask>>i&1:r[i//b]+=1;c[i%b]+=1
        if not match or max(r+c)<2:bins[tuple(r+c)].append(mask)
    return list(bins.values())

def costs(a,b,s,e):
    classes=fibres(a,b,s)
    need=2*e+1
    conflict=[(x,y) for group in classes for x,y in combinations(group,2)]
    assert max(map(len,classes))==factorial(s)
    def solve(pairs):
        # Enumerate ALL possible single tests. Safely merge identical
        # response patterns on required pairs. Repetitions remain legal.
        first={}
        for h in range(1<<(a*b)):
            pat=tuple(int(bool(x&h)!=bool(y&h)) for x,y in pairs)
            if any(pat):first.setdefault(pat,h)
        for n in range((a*b)*need+1):
            for H in combinations_with_replacement(first,n):
                if all(sum(h[j] for h in H)>=need for j in range(len(pairs))):
                    return [first[h] for h in H]
        raise AssertionError()
    test=solve(conflict)
    # Decode using actual OR outcomes. Enumerate all radius-e corruptions.
    for g in classes:
        indexed={}
        for x in g:
            u=sum((1<<j) for j,h in enumerate(test) if x&h)
            for v in range(1<<len(test)):
                if (u^v).bit_count()<=e:
                    assert indexed.setdefault(v,x)==x
        for x,y in combinations(g,2):
            assert any(bool(x&(1<<i))!=bool(y&(1<<i)) for i in range(a*b))
    return dict(grid=[a,b],s=s,e=e,pairs=len(conflict),fixed=test,
                byMargins=max(len(solve(list(combinations(g,2)))) for g in classes))

def faces(m):
    # every possible OR mask on m pairs of orientations
    X=list(product([0,1],repeat=m))
    top=0
    for word in range(1<<(2*m)):
        hit=lambda x:any(word>>(2*i+j)&1 for i,j in enumerate(x))
        boundary=sum(hit(x)!=hit(x[:i]+(1,)+x[i+1:]) for x in X for i in range(m) if x[i]==0)
        top=max(top,boundary)
    assert top==2**(m-1)
    return top

def collision():
    # Pair of distinct margins-equivalent supports. A two-block common
    # mask may use both orientations. Erasing either orientation can restore separation.
    # Two identical local alphabets with opposite choices lit separately.
    # Every legal one-tile flip changes the result, but not all two-tile
    # assignments are distinguished. Add an asymmetric third test so that
    # all four simultaneous choices are distinguishable.
    a,b,c,d=1,2,1,2
    assert a|c|d==b|c|d and all(a|z!=b|z for z in (c,d))
    assert a|d==b|c
    count=valid=0
    for a,b,c,d in product(range(8),repeat=4):
        count+=1
        if len({a|c,a|d,b|c,b|d})==4:
            valid+=1
            assert all((a|z)!=(b|z) for z in (0,c,d))
            assert all((c|z)!=(d|z) for z in (0,a,b))
    # The full masks may hide a flip even when the four legal outcomes differ.
    assert any(len({a|c,a|d,b|c,b|d})==4 and (a|c|d)==(b|c|d)
               for a,b,c,d in product(range(8),repeat=4))
    return count,valid

def main():
    for s in (1,2,3,4):
        for match in (False,True):
            W=fibres(4,4,s,match)
            assert max(map(len,W))==factorial(s)
    assert all((x&y).bit_count()!=1 for x,y in product((6,9),repeat=2))
    print(json.dumps(dict(tiny=[costs(a,b,s,e) for a,b,s,e in
      [(2,2,2,0),(2,2,2,1),(2,3,2,0),(2,3,2,1),(3,3,2,0),(3,3,3,0)]],
      face=[faces(m) for m in range(1,6)],collision=collision())))
if __name__=='__main__':main()

