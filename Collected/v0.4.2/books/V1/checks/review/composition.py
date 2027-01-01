"""Independent finite checks of the ordered, shared-label, and cut bounds."""
from itertools import product,combinations
from functools import lru_cache,reduce
from operator import or_
from random import Random
from math import comb

def union(xs):
    return reduce(or_,xs,0)

def subsets(xs):
    xs=list(xs)
    return [z for k in range(len(xs)+1) for z in combinations(xs,k)]

def ordered():
    # b=1, two named labels, budgets 0 or 1. All possible downsets are allowed.
    points=range(3)
    cases=0
    for rel in subsets((x,y) for x,y in product(points,repeat=2) if x!=y):
        if any((y,x) in rel for x,y in rel):continue
        if any((x,z) not in rel for x,y in rel for w,z in rel if w==y):continue
        downsets=[D for D in subsets(points) if D and all(y not in D or x in D for x,y in rel)]
        antichains=[D for D in subsets(points) if all(x not in D or y not in D for x,y in rel)]
        for budget in product(range(2),repeat=3):
            if any(budget[x]<budget[y] for x,y in rel):continue
            columns=[(p,f) for p in points for f in range(1+2*budget[p])]
            rows={sum(1<<i for i,(p,f) in enumerate(columns) if p in D and not (f&a)) for D in downsets for a in (0,1,2)}
            @lru_cache(None)
            def cost_max(covered):
                return max([0]+[1+cost_max(covered|y) for y in rows if y&~covered])
            def feasible_max(lst,seen,priv):
                best=len(priv)
                for i,row in enumerate(lst):
                    if row&~seen and all(x&~row for x in priv):
                        best=max(best,feasible_max(lst[i+1:],seen|row,[x&~row for x in priv]+[row&~seen]))
                return best
            width_sum=sum(max(len(s) for s in antichains if all(budget[x]>=j for x in s)) for j in (0,1))
            assert feasible_max(list(rows),0,[])==width_sum
            assert cost_max(0)==sum(1+d for d in budget)
            cases+=1
    print("ordered 3-point labeled posets + budgets",cases)

def shared():
    # q=2, two classes, labels from a 4-element pool.
    supports=[(a,b) for a,b in combinations(range(1,16),2) if not (a&b)]
    req=list(product((1,2,3),range(2)))
    tests=subsets(req)
    choices=subsets(range(4))
    observed={T:[] for T in tests}
    for left,right in product(supports,repeat=2):
        rows=left+right
        edges={(E,d):[sum(1<<j for j,a in enumerate(rows) if E&(1<<(j//2)) and not (a&f)) for f in ((0,1,2,4,8) if d else (0,))] for E,d in req}
        available={idx:{p for p in req if all(e&sum(1<<i for i in idx) for e in edges[p])} for idx in choices}
        for T in tests:observed[T].append(next(len(idx) for idx in choices if set(T)<=available[idx]))
    for T in tests:
        def opt(op):
            return min(sum(counts) for counts in product(range(3),repeat=2) if all(op(n for j,n in enumerate(counts) if E&(1<<j))>d for E,d in T))
        assert (min(observed[T]),max(observed[T]))==(opt(sum),opt(max))
    print("shared supports instances",len(supports)**2*len(tests))

def tree(seed):
    rng=Random(seed)
    # Nonuniform tree with four leaves and two coordinates.
    n=4
    root=((0,(1,2)),3)
    menus=[[(rng.randrange(5),rng.randrange(5),rng.randrange(4),rng.randrange(8)) for _ in range(3)] for _ in range(n)]
    K=list({(rng.randrange(16),rng.randrange(16)) for _ in range(3)})
    d=seed%3
    F=[f for f in range(8) if f.bit_count()<=d]
    def sums(items):
        return sum(x[0] for x in items),sum(x[1] for x in items)
    def rows(leaves):
        for ids in product(range(3),repeat=len(leaves)):
            u=[menus[i][j] for i,j in zip(leaves,ids)]
            yield sum(x[2] for x in u),ids,sums(u),union(x[3] for x in u)
    def plus(x,y):
        return (x[0]+y[0],x[1]+y[1])
    def build(t):
        if isinstance(t,int):
            leaves=[t]
            choices=list(rows(leaves))
        else:
            L,C=build(t[0])
            R,D=build(t[1])
            leaves=L+R
            choices=[(c+d,x+y,plus(u,v),a|b) for c,x,u,a in C for d,y,v,b in D]
        raw=list(rows(leaves))
        outside=list(rows([j for j in range(n) if j not in leaves]))
        grids=[{z[2][i] for z in raw} for i in range(2)]
        ext=[{z[2][i] for z in outside} for i in range(2)]
        ps=set()
        for k in K:
            for s in product(*ext):
                p=tuple(max((a for a in grids[i] if a+s[i]<=k[i]),default=-1) for i in range(2))
                if min(p)>=0:ps.add(p)
        tab=set()
        for p in ps:
            def first(menu,f):
                return min((z for z in menu if z[2][0]<=p[0] and z[2][1]<=p[1] and not z[3]&f),default=None)
            def search(f):
                row=first(choices,f)
                if row is None:return
                tab.add(row)
                if f.bit_count()<d:
                    for z in [1,2,4]:
                        if z&row[3]:search(f|z)
            search(0)
            for f in F:assert first(tab,f)==first(raw,f)
        b=max(z[3].bit_count() for z in raw)
        assert len(tab)<=len(ps)*comb(b+d,b)
        return leaves,tab
    build(root)

if __name__=="__main__":
    ordered()
    shared()
    for seed in range(250):tree(seed)
    print("250 tree instances passed (child table products, no split optimization)")
