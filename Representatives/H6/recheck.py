"""Python-only cross-check of the exceptional layouts, physical menus and logs."""
from collections import Counter
from itertools import combinations_with_replacement,product
from pathlib import Path
from functools import lru_cache
import sys, json, re, hashlib, tempfile, subprocess, shutil
from verify_five import tight_only, certify, obstacle
root=Path(__file__).resolve().parent
evidence=root/'evidence'
logs=evidence/'rank3'
def run(args):
    return subprocess.run([sys.executable,'-I','-B','-X','utf8',*map(str,args)],check=True,capture_output=True,text=True,encoding='utf8').stdout
def fine(case,layouts):
    # Separate implementation. Enumerate all ternary type counts and case-specific
    # outer profiles. Use a graph-clique bound here instead of the C packing test.
    n=len(case)
    def vec(v):return tuple(v>>i&1 for i in range(3))
    def hits(x,y):return sum(a*b for a,b in zip(vec(x),vec(y)))%2
    D=[tuple(v for v in range(1,8) if hits(v,int(c))) for c in case]
    A=[list(combinations_with_replacement(d,2)) for d in D]
    def state(x):
        u=dict(enumerate(x,1))
        return tuple(min(2,sum(u[i] for i in d)) for d in D)
    rows=[(dict(enumerate(x,1)),state(x)) for x in product(range(3),repeat=7)]
    P=sorted({p for u,p in rows})
    def norm(p,H):return tuple(min(2,p[i]+2-H[i]) for i in range(n))
    @lru_cache(None)
    def N(w):
        return sum(1<<i for i,q in enumerate(P) if min(a+b for a,b in zip(w,q))>=2)
    tot=0;nodes=0
    for J in layouts:
        F=[i for i,k in enumerate(J) if 10<=k<14]
        assert len(F)==2
        H=[1 if k>=14 else 2 for k in J]
        grouped={}
        for u,p in rows:
            if any(p[i]==0 for i in F):continue
            g=[]
            for j,k in enumerate(J):
                if k<10:
                    a,b=A[j][k]
                    v=min(u[a],2) if a==b else int(u[a]>0)+int(u[b]>0)
                elif k<14:
                    v=min(p[j],1+int(u[D[j][k-10]]>0))
                else:v=int(u[D[j][k-14]]>0)
                assert v<=p[j]
                g.append(v)
            tag=tuple(tuple(i for i,(a,b) in enumerate(A[j]) if u[a]+u[b]>0) for j in F)
            grouped.setdefault(tag,set()).add((N(norm(g,H)),N(norm(p,H))))
        for z in product(range(10),repeat=2):
            R=set()
            for tag,intervals in grouped.items():
                if all(i in row for i,row in zip(z,tag)):R.update(intervals)
            nodes+=certify(tight_only(R),(J,z))
            tot+=1
    return tot,nodes
def main():
    if not __debug__:raise RuntimeError("no -O")
    obstacle()
    r=json.loads((logs/'rank3.json').read_text(encoding='ascii'))
    assert set(r)=={'1243','1247','12435','124356','1243567'}
    for case in r:
        layouts=[];summary=Counter()
        files=list(logs.glob(case+'-*.log'))
        expected=set(range(len(files)))
        for path in files:
            lines=path.read_text('ascii').splitlines()
            i,m=map(int,lines[0].split('shard=')[1].split('/'))
            assert m==len(files)
            expected.remove(i)
            assert lines[-1].startswith('END ') and 'UNRESOLVED' not in path.read_text('ascii')
            values={a:int(b) for a,b in re.findall(r'(\w+)=(\d+)',lines[-1])}
            assert values['fails']==0 and values['reps']==r[case]['checked']
            summary.update(values)
            for s in lines:
                if s.startswith('RESTORED'):layouts.append(tuple(map(int,s.split()[1:])))
        assert not expected and len(layouts)==len(set(layouts))==r[case]['refine']
        assert all(summary[k]==r[case][k] for k in ('checked','nodes','extra','refine','fails','labelled'))
        assert summary['labelled']==18**len(case)
        cnt,nodes=fine(case,layouts) if layouts else (0,0)
        assert cnt==summary['extra']
        print(case,'refined',len(layouts),'pair layouts',cnt,'clique search trees, total nodes',nodes,flush=True)

    with tempfile.TemporaryDirectory(dir=root) as d:
        script=Path(d)/'menus.py'
        shutil.copyfile(root/'menus.py',script)
        print(run([script,'--json']),end='')
        assert json.loads(script.with_suffix('.json').read_text('utf8'))==json.loads((root/'menus.json').read_text('utf8'))
    if '--five' in sys.argv:
        check=[json.loads(s) for s in run([root/'verify_five.py']).splitlines()]
        assert check==[json.loads(s) for s in (root/'result.jsonl').read_text('utf8').splitlines()]
        print('five-column Python cross-check',check[-1])
    manifest=root/'SHA256SUMS.txt'
    if manifest.exists():
        for row in manifest.read_text('utf8').splitlines():
            sha,name=row.split('  ',1)
            assert hashlib.sha256((root/name).read_bytes()).hexdigest()==sha,name
    print('PASS')
if __name__=='__main__':main()
