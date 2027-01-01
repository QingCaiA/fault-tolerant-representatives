"""Exact checks for the 52-board example. Python 3.11+, standard library only."""
from collections import Counter
from fractions import Fraction as F
from itertools import product, combinations
from math import comb, prod, factorial
import json, hashlib
from pathlib import Path

B,A,S=3,17,10
GROUPS=((2,4),(7,3),(7,3))

def local(r,m):
    for u,z,d in product(range(2),repeat=3):
        e=3-u-z-d
        weight=prod(range(4-e,4))*m**z*(2*r)**d
        scale=(F(r-1,2*r) if d else F(1))*F(m-z,m)
        yield (u,e,z,d,weight,scale*(3-e)/3,scale)

def bounds(groups,a,s):
    cases=[]
    for x in product(*(local(*g) for g in groups)):
        if sum(z[0] for z in x)>1:continue
        n=prod(z[4] for z in x)
        w=[prod(z[5] for z in x)]
        for i in range(3):
            w.append(0 if any(z[0] for z in x) else prod(z[6 if i==j else 5] for j,z in enumerate(x)))
        assert bool(max(w)) == (sum(z[1]==3 for z in x) + int(any(z[0] for z in x))<=1)
        cases.append((n,w,x))
    mass=sum(n for n,w,x in cases)
    aver=[sum(n*w[i] for n,w,x in cases)/mass for i in range(4)]
    lows=[min(w[0] for n,w,x in cases if w[0])]
    lows.extend(min(w[i] for n,w,x in cases if not w[0] and w[i]) for i in range(1,4))
    price=sum(u/j for u,j in zip(aver,lows))
    margins=[sum(n for n,w,x in cases if not any(z[0] for z in x))]
    for i,(r,m) in enumerate(groups):
        def count(func):return sum(n*func(x[i]) for n,w,x in cases)
        margins.extend([F(mass,3),count(lambda v:v[0]),count(lambda v:F(1-v[0],3)),
            count(lambda v:F(v[2],m)),count(lambda v:F(1-v[2],3)),count(lambda v:F(v[3],3*r)),
            count(lambda v:F(1-v[3],3)),count(lambda v:F(2*r-v[3],3*r)),count(lambda v:F(3-v[1],3)),
            count(lambda v:F(m-v[2],m))])
    eps=F(min(margins),mass)
    p=F(comb(2*s,s)+(a+1)*comb(2*s,s-1),comb(a+1+2*s,s))
    assert p*price<eps<F(1,10)
    assert len(cases)==256 and (price,p,eps)==(F(2361800,534573),F(2483,365893),F(13255,356382))
    for h in (F(a,2*a+1)+F(s*(a+1),(a+1+2*s)*(2*a+1)),F(s,a+1+2*s)):
        assert F(1,10)<h<F(9,10)
    assert F(s*(a+1),a+1+2*s)>2
    return dict(types=len(cases),mass=mass,probes=aver,minimum=lows,K=price,p=p,eps=eps,pK=p*price,
        core_injections=mass*3**sum(g[0] for g in groups))

def boards(groups,a,s):
    cursor=0
    def pool(n):
        nonlocal cursor
        v=list(range(cursor,cursor+n))
        cursor+=n
        return v
    lists=[]
    core=[]
    shared=pool(1)[0]
    for r,m in groups:
        blocks=[pool(3) for _ in range(r)]
        C,E=pool(m),pool(3)
        sub=blocks+[C+E,sum(blocks,[])+E,E+[shared]]
        lists+=sub
        core.append((blocks,C,E,sub))
    H,tail=pool(2*a+1),pool(2*s)
    lists+=[H]*a+[H+tail]*s
    return shared,core,H,tail,lists,cursor

def mask(x):return sum(1<<v for v in x)

def local_check(rec,q):
    blocks,C,E,ls=rec
    r,m=len(blocks),len(C)
    counts=Counter()
    for x in product(*ls):
        if len(set(x))==len(x):counts[mask(x)]+=1
    # Reconstruct all eight types from the occupancies, without assuming
    # that the count of list injections is constant across types.
    types=Counter()
    cb,eb,qb=mask(C),mask(E),1<<q
    alpha=F(m-1,r-1)
    h=[]
    # One actual kernel generator: E omits its last element, A choices all 0.
    base=[v[0] for v in blocks]+E[:2]
    for z in C:h.append((mask(base+[z]),alpha.denominator))
    for v in blocks:
        for z in v[1:]:h.append((mask(base+[z]),-alpha.numerator))
    assert all(x in counts for x,y in h)
    ns=0
    for x,mul in counts.items():
        u,z,e=int(bool(x&qb)),int(bool(x&cb)),(x&eb).bit_count()
        d=3-u-z-e
        assert d in (0,1) and mul==2**d*factorial(e)
        types[u,z,d]+=mul
        if not u:
            assert sum(w for y,w in h if not x&y)==0
            ns+=1
    assert all(types[u,z,d]==n*3**r for u,e,z,d,n,*_ in local(r,m))
    byq=[sum(y for key,y in types.items() if key[0]==k) for k in range(2)]
    return dict(boards=len(ls),occupancies=len(counts),injections=byq,ordinary_probes=ns,
                kernel_terms=len(h),multiplicities=sorted(set(counts.values())))

def policy(shared,core,H,Fpool,ls,n):
    def first(h):
        row=[]
        for blocks,C,E,_ in core:
            row.extend(A[h] for A in blocks)
            rem=[v for v in E if v!=E[h]]
            row.extend([C[h],*rem])
        return row+(H[:A]+Fpool[:S] if h!=1 else H[-A:]+Fpool[-S:])
    def second(avoid):
        def free(v):return [x for x in v if x not in avoid]
        row=[]
        for blocks,C,E,_ in core:
            allowed=[free(x) for x in blocks]
            row.extend(v[0] for v in allowed)
            row.extend([free(C)[0],next(v[1] for v in allowed if len(v)>=2),free(E+[shared])[0]])
        hs=free(H)
        row+=hs[:A]+(hs[A:]+free(Fpool))[:S]
        return row
    def legal(row,avoid):
        return len(set(row))==len(row)==len(ls) and not set(row)&avoid and all(x in v for x,v in zip(row,ls))
    firsts=[first(h) for h in range(3)]
    assert not set.intersection(*map(set,firsts))
    paths=0
    sha=hashlib.sha256()
    for b1 in range(-1,n):
        x=next(z for z in firsts if b1 not in z)
        assert legal(x,{b1})
        for b2 in range(-1,n):
            avoid=set(x)|{b2}
            y=second(avoid)
            assert legal(y,avoid)
            # Day two uses only P or qP, hence its occupancy has original
            # positive weight in the explicitly constructed joint table.
            for pools,C,E,_ in core:
                assert sum(len(set(v)&set(y)) for v in pools)==len(pools)+1
                assert len(set(y)&set(C))==1
            assert A<=len(set(y)&set(H))<=A+1
            sha.update(bytes(x+y))
            paths+=1
    return dict(first=firsts,paths=paths,policy_sha256=sha.hexdigest())

def support(b):
    r=3*b-2
    edge_choices=[[(j,t) for j in range(d) for t in (1,2)] for d in (2,r,r)]
    diff={}
    # Enumerate cells incident with the single active point. Other cells
    # are unchanged. A doubled coordinate averages two endpoints.
    for pattern in product((0,1),repeat=3):
        coeff=prod(-c for d,c in zip(pattern,[F(3),F(1,3),F(1,3)]) if d)
        local_choices=[edge_choices[i] if d else list(range([4,b,b][i])) for i,d in enumerate(pattern)]
        z=F(-1)+F(8,3*2**sum(pattern))
        w0=1-coeff
        w1=1+coeff*z
        assert w1>=0 and w0>=0
        size=len(set(product(*local_choices)))
        diff[''.join('D' if d else 'G' for d in pattern)]=size*(int(w1>0)-int(w0>0))
    assert sum(diff.values())==16*r*b
    count=27*3**(2+2*r)*(14*(b+r+r*b)**2-4*b*b-4*r*b)
    return dict(one_change=diff,ordinary_per_tail=count,one_price=sum(diff.values()),
        three_price=3*sum(diff.values()))

def main():
    if not __debug__:raise RuntimeError('run without -O')
    q,core,H,tail,ls,n=boards(GROUPS,A,S)
    local_tests=[local_check(core[i],q) for i in (0,1)]
    for i,j in zip(core[1][3],core[2][3]):assert len(i)==len(j)
    assert (len(ls),n)==(52,123)
    totals=bounds(GROUPS,A,S)
    p,t=local_tests[0]['injections']
    v,u=local_tests[1]['injections']
    assert (p+t)*v*v+2*p*u*v==totals['core_injections']
    tails=sum(comb(2*A+1,A+j)*comb(2*S,S-j)*factorial(A+j)*factorial(S)//factorial(j)
              for j in range(S+1))
    assert tails==factorial(2*A+1)//factorial(A+1)*factorial(A+1+2*S)//factorial(A+1+S)
    price=support(B)
    delta=price['three_price']
    assert 2*len(ls)<n and n-3<price['one_price']
    factor=100*4*23328*54*F(2,3)**52
    assert factor<F(36,100) and 2*F(64,54)*F(2,3)**10<1
    out=dict(boards=len(ls),names=n,group_checks=local_tests,probes=totals,
             injections=totals['core_injections']*tails,
             active_tails=comb(2*A+1,A)*(comb(2*S,S)+comb(2*S,S-1)),
             strategy=policy(q,core,H,tail,ls,n),support=price,
             gap_interval=[delta+9-n,delta+n-9],family_base=factor)
    print(json.dumps(out,indent=2,default=str))
    if '--save-lists' in __import__('sys').argv:
        Path(__file__).with_name('lists52.json').write_text(json.dumps(ls,indent=1)+'\n',encoding='utf8')

if __name__=='__main__':main()
