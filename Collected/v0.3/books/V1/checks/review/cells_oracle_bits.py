"""Independent finite checks for the cell criterion, graph example, oracle and bits."""
from itertools import product, combinations
from functools import lru_cache
from math import comb
from operator import or_
from functools import reduce

def subs(xs):
    xs=list(xs)
    return (u for r in range(len(xs)+1) for u in combinations(xs,r))

def assignments(n,used=0):
    if n==0:yield ();return
    for a in range(used+1):
        for ext in assignments(n-1,max(used,a+1)):
            yield (a,)+ext

def menus(n):
    for copies in product(range(3),repeat=n):
        types=tuple(i for i,k in enumerate(copies) for _ in range(k))
        for labels in assignments(len(types)):
            if len(set(zip(types,labels)))==len(types):yield list(zip(types,labels))

def private(rows,demands):
    for i,(t,a) in enumerate(rows):
        for D in demands:
            if t in D:
                others={b for j,(u,b) in enumerate(rows) if j!=i and u in D}
                if len(others)<=1 and a not in others:break
        else:return False
    return True

def criterion(demands):
    cells=[(t,p) for p,D in enumerate(demands) for t in D]
    best=alpha=0
    for S in subs(cells):
        k=len(S)
        part=list(range(2*k))
        iso=set(range(k))
        for i,(t,_) in enumerate(S):
            for j,(_,p) in enumerate(S):
                if i!=j and t in demands[p]:
                    iso.difference_update([i,j])
                    x,y=part[i],part[j+k]
                    part=[y if z==x else z for z in part]
        if len(iso)==k:alpha=max(alpha,k)
        if all(part[i]!=part[i+k] for i in range(k)):best=max(best,k+len(iso))
    return alpha,best

def cells():
    cases=sorted(menus(3),key=len,reverse=True)
    nofail=[list(zip(ts,[0]*len(ts))) for ts in sorted(subs(range(3)),key=len,reverse=True)]
    for D in product(list(subs(range(3))),repeat=3):
        f0=next(len(m) for m in nofail if private(m,D))
        f1=next(len(m) for m in cases if private(m,D))
        assert criterion(D)==(f0,f1)
    print("all 512 labeled 3-by-3 matrices passed")

def graph():
    # 0,1,2,3 are original vertices and 4,5,6,7 subdivide 02,03,12,13.
    D=[{0,1},{2,3}]+[{u,z} for z,edge in enumerate([(0,2),(0,3),(1,2),(1,3)],4) for u in edge]
    closed=[set.union({u},*(e for e in D if u in e)) for u in range(8)]
    sols=[z for z in product(range(3),repeat=8) if all(sum(z[i] for i in e)>=2 for e in closed)]
    assert min(map(sum,sols))==4
    assert [z for z in sols if sum(z)==4]==[(1,1,1,1,0,0,0,0)]
    def tau0(ts):
        return next(len(r) for r in subs(ts) if all(not set(ts)&e or set(r)&e for e in D))
    assert max(tau0(ts) for ts in subs(range(8)))==5 and tau0(range(8))==4
    rows=list(zip(range(4),range(4)))+[(z,a) for z,pair in enumerate([(0,2),(0,3),(1,2),(1,3)],4) for a in pair]
    assert private(rows,D)
    print("graph F0=5, F1=12, tau0 on any max F1 menu=4")

def oracle(h,b,r,d):
    def pool(j,k):
        return [x+4*y for x,y in product(range(4),repeat=2) if x.bit_count()<=j and y.bit_count()<=k]
    rows=pool(h,b)
    requests=pool(r,d)
    def menu(W):
        @lru_cache(None)
        def go(T,U):
            seen_t=reduce(or_,T,0)
            seen_u=reduce(or_,U,0)
            ns=set()
            for q in requests:
                if q&~seen_t or any(not (x&q) for x in T):continue
                if not any(not (g&(q|~seen_u)) and all(g&u for u in U) for g in rows):continue
                possible=[x for x in W if not x&q]
                if not possible:ns.add((T,U|{q}))
                else:ns.update((T|{x},U) for x in possible)
            if not ns:
                assert all(any(not (q&x) for x in W)==any(not (q&x) for x in T) for q in requests)
                return 0
            return 1+max(go(a,b) for a,b in ns)
        return go(frozenset(),frozenset())
    calls=max(menu(W) for W in subs(rows))
    assert calls==comb(h+r,h)*comb(b+d,b)
    return 1<<len(rows)

def matchings(b):
    n=2**(b+1)-1
    ids=list(product(range(1,n+1),range(2)))
    seen=set()
    for x in product((0,1),repeat=n-1):
        allowed=[[(v,a),(v//2,a^x[v-2]) if v>1 else "*"] for v,a in ids]
        def solve(i,used):
            if i==len(allowed):
                yield ()
                return
            for r in allowed[i]:
                if r not in used:
                    for suffix in solve(i+1,used|{r}):yield (r,)+suffix
        outputs=[]
        for w in range(2**b,n+1):
            sols=list(solve(0,{(w,0)}))
            assert len(sols)==1
            outputs+=sols
        assert len(set(outputs))==2**b
        seen.add(tuple(outputs))
    assert len(seen)==2**(n-1)
    print("all depth",b,"inputs recovered",len(seen))

if __name__=="__main__":
    cells()
    graph()
    print("oracle total menus",sum(oracle(*x) for x in product(range(2),repeat=4)))
    for b in (1,2):matchings(b)
