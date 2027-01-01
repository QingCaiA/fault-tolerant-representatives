"""Finite direct checks for the two-per-bitmap lower bound."""
from itertools import combinations,product

def fixed(d):
    assert d>=10
    V=range(d)
    group=lambda i:i%5
    N=[{j for j in V if (group(i)-group(j))%5 in (1,4)} for i in V]
    names={frozenset([i]) for i in V}
    names|={frozenset([i,j]) for i,j in combinations(V,2) if i not in N[j]}
    names|={frozenset(N[i]-{j}) for i in V for j in N[i]}
    prev=[{t for t,c in enumerate(names) if i in c} for i in V]
    for i in V:
        assert {j for j in V if prev[i].isdisjoint(prev[j])}==N[i]
        for j in N[i]:assert frozenset(N[i]-{j}) in names
        assert all(N[i]-c for c in names)
        for j in V:
            if group(i)!=group(j):assert any((N[i]&N[j])<=c for c in names)
        U={i}
        for _ in range(4):U=set.union(*(N[v] for v in U))
        assert U==set(V)
    choices=[(group(i),(group(i)+1+(i//5)%2)%5) for i in V]
    for g in range(5):
        assert set.intersection(*(set(choices[i]) for i in V if group(i)==g))=={g}
        digits=[i for i in V if g in choices[i]]
        assert len(digits)==len(set(digits))
    if d<=15:
        works=[v for v in product(*choices)
               if all(v[i]!=v[j] for i,j in combinations(V,2) if group(i)!=group(j))]
        assert works==[tuple(map(group,V))]
    return [d,2*d,len(names)]

if __name__=="__main__":
    if not __debug__:raise RuntimeError("enable assertions")
    print([fixed(d) for d in (10,11,12,15,20,41,100)])
