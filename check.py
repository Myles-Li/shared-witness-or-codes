"""Check the package, recompute grouped results and optionally compare a new run."""
from pathlib import Path
from collections import defaultdict
from statistics import mean,median
import hashlib,json,sys,subprocess
base=Path(__file__).resolve().parent
def digest(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def rows(p):return [json.loads(l) for l in p.read_text(encoding='utf8').splitlines()]
def stable(x):
    if type(x)==dict:return {k:stable(v) for k,v in x.items() if k not in
        ('prep','fit','sec','calSec','build','median_us','p90_us','textSec')}
    if type(x)==list:return list(map(stable,x))
    return x
def summary(folder):
    agg=defaultdict(list)
    for tag in ('movies','acl','controls','strong'):
        a=rows(folder/(tag+'.jsonl'))
        if tag in ['movies','acl']:
            assert len([r for r in a if r.get('chosen')])==(24 if tag=='movies' else 48)
            print(a[0])
        for r in a:
            if r.get('chosen'):
                agg[tag,r['wording'],r['method'],r['mode']].append(r['test'])
            if 'robust' in r:agg[r['tag'],'post',r['robust']].append(r['test'])
            if 'diagnostic' in r:
                for z in ['recal','curve']:agg[r['tag'],z,r['diagnostic']].append(r[z])
            if 'width' in r:agg['extra',str(r['width'])].append(r['test'])
            if 'swaps' in r:assert r['both']==(0 if r['swaps']=='split' else r['n'])
            if 'simple' in r:print(r['simple'],r['ok'],r['fp'],r['size'])
            if 'source' in r:print(r)
        for method in sorted(set(r['method'] for r in a if 'method' in r)):
            tt=[r for r in a if r.get('method')==method]
            cost=sum(r.get('fit',0) for r in tt)
            cal=sum(r['cal']['sec'] for r in tt if 'cal' in r)
            print(tag,method,'fit total %.2fs cal total %.2fs'%(cost,cal))
    print('group / correct, false positives, wrong names, totals, correct %, FP %, mean candidates or comparisons, median seconds')
    for key,arr in agg.items():
        assert len(arr)==3
        z=[sum(r[k] for r in arr) for k in ['ok','fp','wrong','npos','nneg']]
        assert all(0<=r['ok']+r['wrong']<=r['npos'] and 0<=r['fp']<=r['nneg'] for r in arr)
        print('/'.join(key),*z,'%.3f %.3f %.1f %.4f'%(100*z[0]/z[3],100*z[1]/z[4],
                   mean(r.get('work',0) for r in arr),median(r.get('sec',0) for r in arr)))
    assert [r['ok'] for r in agg['movies','id','whole','scan']]==[3158,3329,2968]
    assert [r['ok'] for r in agg['movies','id','parts','scan']]==[2240,2834,2658]
    assert all(r['ok']==3938 and r['fp']==0 for r in agg['movies','id','slots','slots'])
    hard=rows(folder/'hard.jsonl')
    assert len(hard)==24
    for k,target in [(7,[(28561,11052),(29473,6388)]),(8,[(28699,3706),(25388,2389)])]:
        for m,(a,b) in zip(('parts','whole'),target):
            trial=[r for r in hard if r['source']=='fit' and r['method']==m and r['cutoff']==k]
            assert (sum(r['ok'] for r in trial),sum(r['fp'] for r in trial))==(a,b)
    return agg
def check():
    manifest=base/'SHA256SUMS'
    for line in manifest.read_text(encoding='utf8').splitlines():
        h,p=line.split('  ')
        if digest(base/p)!=h:raise ValueError(p)
    cpp=subprocess.check_output([sys.executable,'-B',str(base/'finite.py')])
    assert json.loads(cpp)==json.loads((base/'results/finite.json').read_bytes())
    log=(base/'results/lean.txt').read_text(encoding='utf8')
    src=(base/'Pairing.lean').read_text(encoding='utf8')
    for s in src.splitlines():
        if s.startswith('#print axioms '):assert "'Pairing."+s.split()[-1]+"' " in log
    assert not any(k in log+src for k in ['sorry','admit','error:'])
    summary(base/'results')
def rerun(path):
    folder=Path(path).resolve()
    folder.mkdir(parents=True,exist_ok=False)
    for name,args in [('movies',['bench.py','movies',folder]),
                      ('acl',['bench.py','acl',folder,folder/'movies.jsonl']),
                      ('controls',['controls.py',folder]),('strong',['strong.py',folder]),('hard',['hard.py',folder])]:
        p=folder/(name+'.jsonl')
        with p.open('wb') as out:
            subprocess.run([sys.executable,'-B','-X','utf8',*args],cwd=base,stdout=out,check=True)
        if stable(rows(p))!=stable(rows(base/'results'/p.name)):
            raise ValueError('Inspect numerical differences in '+p.name)
        print(name,'matched except timings',flush=True)
    independently=json.loads(subprocess.check_output([sys.executable,'-B','failures.py',folder],cwd=base))
    assert independently==json.loads((base/'results/failures.json').read_bytes())
    print('Independent truncation audit matched')
if __name__=='__main__':
    check()
    if len(sys.argv)>1:rerun(sys.argv[1])
