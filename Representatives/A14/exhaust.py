"""Rebuild and compare both finite proofs. Python 3.11+, C11 compiler, no dependencies."""
from pathlib import Path
from hashlib import sha256
from itertools import combinations, permutations, product
from functools import cache
from collections import Counter
import json, tempfile, subprocess, sys, argparse
import seed
root=Path(__file__).resolve().parent
def require(x, msg):
    if not x: raise RuntimeError(msg)
def sha(x):return sha256(x).hexdigest()
def hashfile(f):return sha(f.read_bytes())
def call(args,wd,data=None):
    p=subprocess.run(args,cwd=wd,input=data,stdout=subprocess.PIPE,stderr=subprocess.PIPE)
    require(not p.returncode and not p.stderr,(args,p.returncode,p.stdout[-500:],p.stderr[-500:]))
    return p.stdout.replace(b'\r',b'')
def read5(raw,mode):
    stats=[]; menus=[]; totals=[]
    for line in raw.decode('ascii').splitlines():
        if line.startswith('FIVE '):
            n,*x=map(int,line.split()[1:])
            require(n==9 and len(x)==15,'five positions on more than nine points')
            menus.append(tuple(tuple(sorted(x[i:i+3])) for i in range(0,15,3)))
        elif line.startswith('DONE '):totals=list(map(int,line.split()[1:]))
        else:stats.append(list(map(int,line.split())))
    if mode=='five':
        require(len(stats)==100 and all(a[:3]==[i,*sorted(seed.seeds())[i][:2]] and a[3]==a[4] for i,a in enumerate(stats)),'first seeds')
    else:
        require(len(stats)==sum(totals) and len(set(a[0] for a in stats))==sum(totals) and
                totals==[5,11,26,33,28,17,10,4,1,1],'second seeds')
    require(all(a[-1]==0 for a in stats),'survivors')
    require(len(menus)==sum(a[-2 if mode=='five' else -3] for a in stats),'five total')
    summary=[sum(a[i] for a in stats) for i in ([4,5,6,7] if mode=='five' else [3,5,7,9])]
    return menus,dict(summary=summary,columns=('id d z projections n3 n4 n5 n6' if mode=='five' else
         'code d tested3 n3 tested4 n4 tested5 n5 tested6 n6'),rows=stats,sha256=sha(raw))
def points(x):return tuple(i for i in range(9) if (x>>i)&1)
def partitions(mask):
    if mask==0:yield ();return
    i,*rest=points(mask)
    for a,b in combinations(rest,2):
        x=1<<i|1<<a|1<<b
        for sub in partitions(mask^x):yield tuple(sorted((x,*sub)))
@cache
def rename(k):
    return tuple(sum(1<<k[i] for i in points(x)) for x in range(512))
def image(g,p):return tuple(sorted(p[x] for x in g))
def tobase(g):
    f=[0]*9
    for i,x in enumerate(g):
        for j,u in enumerate(points(x)):f[u]=3*i+j
    return rename(tuple(f))
def catalogue(menus):
    groups=sorted(partitions(511))
    require(len(set(groups))==280,'280 partitions')
    ids={g:i for i,g in enumerate(groups)}
    a=ids[(7,56,448)]
    # The first menu is fixed. Its stabilizer has order 6^4.
    P=list(permutations(range(3)))
    moves=[]
    for u,b,c,d in product(P,repeat=4):
        perm=rename(tuple(3*u[i]+q[j] for i,q in enumerate((b,c,d)) for j in range(3)))
        moves.append(tuple(ids[image(g,perm)] for g in groups))
    require(len(set(moves))==1296,'stabilizer')
    best=[min(m[i] for m in moves) for i in range(280)]
    tie=[[m for m in moves if m[i]==best[i]] for i in range(280)]
    @cache
    def fix(r):
        j=min(best[i] for i in r)
        return min(tuple(sorted((m[r[0]],m[r[1]],m[r[2]],m[r[3]])))
                   for i in set(r) if best[i]==j for m in tie[i])
    @cache
    def form(g):
        return (a,)+min(fix(tuple(sorted(ids[image(h,tobase(ch))] for h in g[:i]+g[i+1:])))
                        for i,ch in enumerate(g))
    C=[Counter(form(tuple(sorted(g))) for g in rows) for rows in menus]
    require(set(C[0])==set(C[1]),'orbit mismatch')
    return [dict(masks=[groups[i] for i in r],counts=[d[r] for d in C]) for r in sorted(C[0])]
def run(out,cc):
    out.mkdir(exist_ok=False,parents=True)
    stock=sorted(seed.seeds())
    data=''.join(' '.join(map(str,[i,*t]))+'\n' for i,t in enumerate(stock)).encode('ascii')
    require(len(set(stock))==100,'seed count')
    (out/'pairs.txt').write_bytes(data)
    record={'pairs_sha256':sha(data),'cc':subprocess.check_output([cc,'--version']).decode().splitlines()[0],
            'src':{f:hashfile(root/f) for f in ['exhaust.py','seed.py','five.c','base.c','independent.c']}}
    menus=[]
    with tempfile.TemporaryDirectory(dir=out) as name:
        wd=Path(name).resolve()
        for k in ['five','independent']:
            exe=wd/(k+'.exe')
            call([cc,'-O3','-std=c11','-Werror','-Wall','-Wextra',str(root/(k+'.c')),'-o',str(exe)],wd)
            raw=call([str(exe)],wd,data if k=='five' else b'')
            g,s=read5(raw,k)
            menus.append(g);record[k]=s
            print(k,s['summary'],flush=True)
    cases=catalogue(menus)
    record['orbits']=len(cases)
    print('orbits',len(cases),flush=True)
    for f,r in [('catalogue.json',cases),('exhaustion.json',record)]:
        (out/f).write_text(json.dumps(r,indent=1)+'\n','utf8')
if __name__=='__main__':
    ap=argparse.ArgumentParser()
    ap.add_argument('out',type=Path)
    ap.add_argument('--cc',default='clang')
    a=ap.parse_args();run(a.out.resolve(),a.cc)
