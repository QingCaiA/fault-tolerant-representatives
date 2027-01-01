"""Independent finite cross-checks. Standard library Python 3, no manuscript imports."""
from itertools import combinations_with_replacement as multi, combinations, product
from collections import Counter


def pressure(n):
    for k in range(3):
        for u in multi(range(2*n), k):
            yield tuple(u.count(i) for i in range(n)),tuple(u.count(i+n) for i in range(n))


def reduces():
    caps = count = admitted = 0
    for c0 in range(2,7):
        for tail in multi(range(3,7),4):
            c=(c0,)+tail
            caps+=1
            rows=[tuple(q.count(i) for i in range(5)) for q in multi(range(5),4) if all(q.count(i)<=c[i] for i in range(5))]
            a=[1 if c[i]==2 else 2 for i in range(5)]
            def passing(test):
                return sum((1<<i) for i,w in enumerate(rows) if test(w))
            aux=[]
            for i,j in combinations(range(5),2):
                aux.append(passing(lambda w:w[i] and w[j]))
                aux.append(passing(lambda w:w[i]<=a[i] and w[j]<=a[j]))
            for i in range(5):
                aux.append(passing(lambda w:w[i]>=2))
                aux.append(passing(lambda w:1<=w[i]<=a[i]))
                aux.append(passing(lambda w:w[i]<a[i]))
                if c0==2 and i:
                    aux.append(passing(lambda w:w[0]<=1 and w[i]))
            for p,r in pressure(5):
                count+=1
                intended=passing(lambda w:all(r[i]<=w[i]<=c[i]-p[i] for i in range(5)))
                covered=0
                for bitset in aux:
                    if not (bitset & ~intended):
                        covered |= bitset
                assert covered==intended,(c,p,r)
                admitted+=intended.bit_count()
    print("fourjobs reduction: capacities, tests, admitted load-test pairs",caps,count,admitted)


def projections(table):
    return tuple(len({tuple(row[j] for j in s) for row in table}) for k in range(1,4) for s in combinations(range(3),k))


def incidence(menu,c):
    slots=[i for i,size in enumerate(c) for _ in range(size)]
    result={}
    for row in menu:
        x=Counter(slots[j] for j in row)
        result[row]=frozenset((p,r,f) for p,r in pressure(len(c)) if all(r[i]<=x[i]<=c[i]-p[i] for i in range(len(c))) for f in (-1,0,1) if f!=row[0])
    return result


def pairs():
    allslots=set(range(13))
    cap=(2,2,3,3,3)
    matrices=[]
    for B,C in [(allslots-{6},allslots-{2,3,6}),(allslots-{3},allslots-{3,5,6})]:
        table=[row for row in product((0,1),B,C) if len(set(row))==3]
        matrix=incidence(table,cap)
        matrices.append(matrix)
        print("onegap full menu: projections, column count",projections(table),len(set().union(*matrix.values())))
    assert Counter(matrices[0].values())==Counter(matrices[1].values())
    sample=[(a,b,c) for a in (0,1) for b,c in ((5,4),(5,8),(5,11),(7,8),(7,11),(10,11),(5,2),(7,2),(10,2),(1-a,4))]
    matrix=matrices[1]
    assert set().union(*(matrix[w] for w in sample))==set().union(*matrix.values())
    print("onegap Q: projections",projections(sample))
    # Jointly check AB and C without assuming who must supply a second D.
    matrix=matrices[0]; allcols=set().union(*matrix.values())
    Bs={tuple(sorted((x,j,k,l))) for x,j,k,l in product((2,3),(4,5),(7,8,9),(10,11,12))}
    # AB<=8 forces B to use exactly one slot in each outside class at each anchor.
    # Find all possible C-slot sets given |C|<=4, covering J,K,L.
    Cs={frozenset((j,k,l,h)) for j,k,l,h in product((4,5),(7,8,9),(10,11,12),allslots-{2,3,6})}
    candidates=0
    for cset in Cs:
        available={}
        for a in (0,1):
            required={t for t in allcols if t[-1]==1-a}
            available[a]=[bs for bs in Bs if required.issubset(set().union(*(matrix.get((a,b,c),set()) for b in bs for c in cset)))]
        candidates+=len(available[0])*len(available[1])
    assert not candidates
    print("onegap P: choices surviving AB<=8 and C<=4",candidates)
    cap=(2,3,3,3,3)
    four=[(a,b,c,1-a) for a,b,c in product((0,1),range(2,14),range(2,14)) if b!=c]
    matrix=incidence(four,cap)
    patterns=set(matrix.values())
    assert all(s-set().union(*(r for r in patterns if r!=s)) for s in patterns)
    print("fourjobs equality graph: rows, distinct forced patterns, feasible columns",len(matrix),len(patterns),len(set().union(*patterns)))


def anchors():
    instances=tasks=0
    for m in range(2,7):
        D=set(range(m)); subsets=[set(i for i in D if (1<<i)&mask) for mask in range(2**m)]
        for B,C in product(subsets,repeat=2):
            instances+=1
            H={a for a in D if (B|C)-{a}}
            h=len(H)
            predicted={0} if not B else {h} if not C else set(range(h+1)) if h==m-1 else set(range(int(len(C)==1),m+1-int(len(B)==1)))
            best=set()
            for T in subsets:
                if T-H: continue
                def need(S,Z):
                    if not S:return 0
                    if Z-S:return 1
                    return 2 if len(Z)>=2 else 99
                costs=need(T,B),need(H-T,C)
                if max(costs)>=99:continue
                y=len(T)
                assert y in predicted
                goal=tuple(int(t>0)+int(t==h==m) for t in (y,h-y))
                assert all(a>=b for a,b in zip(costs,goal))
                if costs==goal:best.add(y)
            assert predicted==best,(m,B,C,predicted,best)
            tasks+=len(best)
    print("onegap anchors m=2..6: pairs of eligibility sets, simultaneous y choices",instances,tasks)


def ladder():
    n=10; words=sorted(v for v in product(range(2),repeat=n) if all(i*j==0 for i,j in zip(v,v[1:])))
    patterns={v:sum((a!=b)<<i for i,(a,b) in enumerate(zip(v,v[1:]))) for v in words}
    feasible=0; first=set(); forced=set()
    for p,f in product(range(2**(n-1)),range(-1,n-1)):
        legal=[v for v in words if not p & ~patterns[v] and (f<0 or (v[f]==v[f+1]==0))]
        if legal:
            feasible+=1;first.add(legal[0])
            if len(legal)==1:forced.add(legal[0])
    print("weights ladder: rows, feasible tests, forced singles, distinct first rows, exact service sets",len(words),feasible,len(forced),len(first),len(set(patterns.values())))


def static_types():
    # Pairwise intersecting types plus the empty type. Distinct types may be redundant.
    occupied=[set(z) for z in ("z","za","zb","zab","")]
    def audit(masses):
        for y in occupied+[set()]:
            for u in ("","z","a","b"):
                active=[m for m,w in zip(masses,occupied) if m and not (w & (y|set(u)))]
                yield sum(active),1 if active else float("inf")
    a,b=tuple(audit((1,1,1,1,1))),tuple(audit((2,0,0,2,1)))
    assert a==b
    print("E.2 original vs reduced table: equal weight and cost audits",len(a))


if __name__=='__main__':
    reduces()
    pairs()
    anchors()
    ladder()
    static_types()
