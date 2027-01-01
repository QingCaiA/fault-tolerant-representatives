"""Independent exact checks of the positive search counts and raw two-bank menu."""
from collections import Counter
from fractions import Fraction as Q
from itertools import product
from pathlib import Path
import argparse, json
from verify import L,V,Fold,ROOT,fmt

def positive(path):
    rows={}
    for line in path.read_text("ascii").splitlines():
        tag,*nums=line.split()
        t,*v=map(int,nums)
        assert tag=='positive' and t not in rows
        rows[t]=v
    active=[r for t in sorted(V) if t>0 and len((r:=Fold(t)).c)>=13]
    assert set(rows)=={r.t for r in active}
    for r in active:
        t=r.t
        ds=[x for x in r.steps(13) if 0<x<t]
        first=[x for x in r.first(13) if 0<x<t]
        nc,n,k,total,passed,best=rows[t]
        assert (nc,n,k)==(len(r.c),len(ds),len(first))
        assert best<=140 and total>=passed>=0
        if not first:
            assert total==0
            continue
        # Coefficients of prod_x (1 - y z^x)^-1. Repetitions are allowed.
        ways=[Counter() for _ in range(8)]
        ways[0][0]=1
        for x in ds:
            for m in range(1,8):
                for p,w in ways[m-1].items():
                    if x+p<t:
                        ways[m][x+p]+=w
        assert sum(ways[7][t-a] for a in first)==total
    return dict(total_weights=len(rows),nonempty=sum(v[3]!=0 for v in rows.values()),
                tail_multisets=sum(v[3] for v in rows.values()),
                raw_survivors=sum(v[4] for v in rows.values()),
                max_among_survivors=max(v[5] for v in rows.values()))

def rank(rows):
    rows=[list(map(Q,r)) for r in rows]
    n=0
    for j in range(len(rows[0])):
        for i in range(n,len(rows)):
            if rows[i][j]:
                rows[n],rows[i]=rows[i],rows[n]
                u=rows[n][j]
                rows[n]=[x/u for x in rows[n]]
                for k in range(n+1,len(rows)):
                    b=rows[k][j]
                    rows[k]=[v-b*x for v,x in zip(rows[k],rows[n])]
                n+=1
                break
    return n

def menu():
    w=(1,1,13,26,8,4,2,1)
    a=tuple(Q(x,12) for x in w)
    def fits(v):return abs(v.numerator)<16 and v.denominator<16
    full=(1,)*8
    probes=[full]+[tuple(int(j==i) for j in range(8))
                   for i in sorted(range(7),key=lambda x:w[x])]
    A=list(zip(*probes))
    G=[tuple(map(sum,zip(*A))),*A[:7]]
    assert rank(A)==rank(G)==8
    lam=(a[7],*(x-a[7] for x in a[:7]))
    y=tuple(sum(v*b for v,b in zip(a,p)) for p in probes)
    assert all(map(fits,y)) and y[0]>y[-1] and sorted(y[1:])==list(y[1:])
    assert lam[0]>0 and min(lam)>=0
    assert tuple(sum(v*b for v,b in zip(lam,p)) for p in zip(*G))==y
    # Exhaust all 8-bit columns; then implement actual shared names.
    words={}
    legal=[]
    for p in product((0,1),repeat=8):
        total=sum(v*b for v,b in zip(a,p))
        if fits(total):
            legal.append(p)
            j=p.index(1) if any(p) else 8
            words.setdefault((j,total),p)
    assert all(p in legal for p in probes)
    # The first column is unrestricted; all others have distinct physical names.
    masks=probes+legal
    left=[(i,i,a[i]/2,{z for z,p in enumerate(masks) if not p[i]}) for i in range(8)]
    right=[(i,0,Q(2),left[i][3].copy()) for i in reversed(range(8))]
    raw=[]
    for z,p in enumerate(masks):
        live=[]
        for i,(u,price,weight,names) in enumerate(left):
            for j,(v,price2,weight2,names2) in enumerate(right):
                if u^v==0 and z not in names and z not in names2:
                    live.append((price+price2,(i,j),weight*weight2))
        assert {x[1][0] for x in live}=={i for i,x in enumerate(p) if x}
        total=sum((x[2] for x in live),Q(0))
        assert fits(total)
        if live:
            price,address,_=min(live)
            assert fits(Q(price)) and sum(x[0]==price for x in live)==1
            assert address==(p.index(1),7-p.index(1)) and price==p.index(1)
            raw.append((str(total),price,address))
        else:
            raw.append(('0',None,None))
    table=list(dict.fromkeys(raw))
    assert len(legal)==172 and len(words)==len(table)==118
    # Zero readback; this is the explicit family with fixed dictionary and length.
    packed=sum(table.index(ans)*118**z for z,ans in enumerate(raw))
    def decode(num,idx,dictionary):
        return dictionary[(num//118**idx)%118]
    assert all(decode(packed,z,table)==x for z,x in enumerate(raw))
    count=Counter(k for k,t in words)
    return dict(weights=list(map(str,a)),probe_totals=list(map(str,y)),address_bits=6,
                A=A,G=G,lambda_values=list(map(str,lam)),rank=8,
                legal=len(legal),answers=len(table),bucket=[count[j] for j in range(9)],
                raw_pairs=len(raw)*64,decoded=len(raw),answer_list=table)

if __name__=='__main__':
    if not __debug__:raise RuntimeError("Run without -O.")
    p=argparse.ArgumentParser()
    p.add_argument('--source',type=Path,default=ROOT/'evidence/positive.txt')
    p.add_argument('--save',type=Path)
    args=p.parse_args()
    res={'menu':menu(),'positive':positive(args.source)}
    txt=json.dumps(res,ensure_ascii=False,indent=2)+'\n'
    if args.save:args.save.write_text(txt,encoding='utf8')
    else:assert txt==(ROOT/'evidence/positive-check.json').read_text('utf8')
    print('PASS',res['menu']['answers'],res['positive'])
