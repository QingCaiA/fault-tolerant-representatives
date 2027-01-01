"""Section 1. Three audit domains on the same nine rows. No external packages."""
from fractions import Fraction as Q
from itertools import combinations

rows=[frozenset(map(int,s)) for s in ('123','456','124','135','256','346')]
rows += [frozenset(range(i,i+3)) for i in (7,10,13)]
M=frozenset(range(9))
F=frozenset([6,7,8])
bans=[frozenset()]+[frozenset([x]) for x in range(1,16)]
hist=[frozenset()]+rows
tests=[[frozenset(i for i in M if not (rows[i] & (Y|b))) for b in bans] for Y in hist]

def solve(eqs,n):
    # Return the unique nonzero support vector, or None if inconsistent or zero occurs.
    # All admissible supports admit an independent system except the full interior.
    piv={}
    for row in eqs:
        a=list(map(Q,row))
        for j in sorted(piv):
            if a[j]:
                u=a[j]
                a=[b-u*c for b,c in zip(a,piv[j])]
        i=next((k for k in range(n) if a[k]),None)
        if i is None:
            if a[n]:return None
            continue
        piv[i]=[x/a[i] for x in a]
    if len(piv)<n:
        assert n==9 and len(piv)==8
        return [Q(1)]*n
    v=[Q(0)]*n
    for j in reversed(sorted(piv)):
        v[j]=piv[j][-1]-sum(piv[j][k]*v[k] for k in range(j+1,n))
    return v if all(x>0 for x in v) else None

def main():
    if not __debug__:raise RuntimeError("Enable assertions.")
    best=[10]*3
    solutions=[]
    for size in range(10):
        for chosen in combinations(range(9),size):
            w=solve([[int(i in a) for i in chosen]+[len(a)] for a in tests[0]],size)
            if w is None: continue
            S=frozenset(chosen)
            x=dict(zip(chosen,w))
            assert F<=S
            # First fresh crew available in a fixed order. Determine actual reachable histories.
            seen={0}
            while True:
                nxt=seen|{1+min(a & F) for h in seen for a in tests[h]}
                if nxt==seen:break
                seen=nxt
            domains=[seen,{0}|{i+1 for i in S},set(range(10))]
            correct={h for h in range(10)
                     if all(sum(x.get(i,0) for i in a)==len(a) and a&S for a in tests[h])}
            valid=[d<=correct for d in domains]
            for j,ok in enumerate(valid):
                if ok:best[j]=min(best[j],size)
            solutions.append((size,valid))
    assert best==[5,7,9] and solutions==[(5,[True,False,False]),(7,[True,True,False]),(9,[True,True,True])]
    print("Section 1: 512 supports, 160 original contexts. Policy / deployed / original minima:",*best)

if __name__=='__main__':main()
