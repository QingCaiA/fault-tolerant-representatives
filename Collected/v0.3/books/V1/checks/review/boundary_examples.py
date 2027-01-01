"""Small instances for comments on Sections 5, 6 and 7. Python 3.11."""
from itertools import product, combinations
from functools import reduce
from operator import or_
from fractions import Fraction

# No full-board data or helper libraries from Volume I are needed.
def sched(one_supplier):
    # One primary and one filler position. Both must have distinct suppliers.
    rows=[(0,1),(1,0)]
    tests=[None,0,1]
    usable=[{x for x in rows if f not in (x if one_supplier else x[:1])} for f in tests]
    return next(len(T) for r in (1,2) for T in combinations(rows,r)
                if all(not R or R.intersection(T) for R in usable))

def rank(m):
    a=[list(map(Fraction,row)) for row in m]
    j=0
    for c in range(len(a[0])):
        u=next((i for i in range(j,len(a)) if a[i][c]),None)
        if u is None:continue
        a[u],a[j]=a[j],a[u]
        for i in range(j+1,len(a)):
            x=a[i][c]/a[j][c]
            if x:a[i]=[y-x*z for y,z in zip(a[i],a[j])]
        j+=1
    return j

def ladder():
    # 4 bits on a two-by-five ladder. A horizontal pair at i uses edges
    # numbered i, i+4. Verticals use 8..12. Label arbitrary subsets of 13 edges.
    words=[w for w in product((0,1),repeat=4) if all(x+y<=1 for x,y in zip(w,w[1:]))]
    def edges(w):
        x=(0,)+w+(0,)
        h=sum((1<<i)+(1<<(4+i)) for i,b in enumerate(w) if b)
        return h+sum(1<<(8+i) for i in range(5) if not(x[i] or x[i+1]))
    m=[edges(w) for w in words]
    svc=[sum(1<<j for j in range(3) if w[j] or w[j+1]) for w in words]
    assert set(svc)==set(range(8))-{2}
    demand_order=sorted(set(svc),key=int.bit_count)
    perm=[svc.index(i) for i in demand_order]
    mat=[[int(svc[i]&d==d) for i in perm] for d in demand_order]
    assert rank(mat)==7
    a,b=[i for i,s in enumerate(svc) if s==7]
    full=[[int(d&s==d) for s in svc] for d in demand_order]
    hits=[0,0]
    for f in range(1<<13):
        split=bool(m[a]&f)!=bool(m[b]&f)
        tests=full+[[int(s==7 and not e&f) for s,e in zip(svc,m)]]
        assert rank(tests)==7+split
        hits[split]+=1
    return hits

def two_positions():
    # Need an avoiding position for both a and b. E coincident, X distinct.
    # The right leaf must be built from the straight-only graph.
    left=[(1,0)]
    straight=[(0,0)]
    augmented=[(0,0),(1,0)]
    # Apply one common permutation of positions to the right leaf.
    def ok(L,R):
        return any(l==tuple(z^flip for z in r) for l,r,flip in product(L,R,(0,1)))
    return ok(left,straight),ok(left,augmented)

if __name__=='__main__':
    assert (sched(False),sched(True))==(2,1)
    assert two_positions()==(False,True)
    print('qualification ban vs supplier withdrawal',sched(False),sched(True))
    print('two-position alignment, straight-only vs inadvertently augmented right',two_positions())
    print('n=4, omission of demand {2}, number of one-name sets with rank 7 or 8:',ladder())
