"""Chapter 4. Rebuild the menus, projections and pressure tests from slot numbers.
Python 3.11. No packages or input files. Do not use -O.
"""
from itertools import combinations, combinations_with_replacement, product
from math import comb

if not __debug__:
    raise RuntimeError("Run without -O")

def subsets(X):
    return [frozenset(a) for k in range(len(X)+1) for a in combinations(X,k)]

def minimal(S):
    return {x for x in S if not any(y!=x and all(u<=v for u,v in zip(y,x)) for y in S)}

def size(Z,Y):
    if not Y: return 0
    if Z-Y: return 1
    return 2 if len(Z)>1 else 1000

def predicted(m,ZB,ZC,s=4):
    D=set(range(m))
    H={a for a in D if (ZB|ZC)-{a}}
    costs=set()
    e=comb(s+1,2)
    for Y in subsets(H):
        b,c=size(ZB,Y),size(ZC,H-Y)
        if b+c<1000:
            costs.add((m,s+b,s+c,m*s+len(Y),m*s+len(H-Y),e+b+c,m*e+len(H)))
    return minimal(costs)

def profile(T):
    return tuple(len({tuple(x[i] for i in I) for x in T})
                 for k in (1,2,3) for I in combinations(range(3),k))

def small():
    cls=(0,0,1,1,2,2,2,3,3,3,4,4,4)
    rows=[(a,b,c) for a,b,c in product(range(2),range(13),range(13)) if len({a,b,c})==3]
    pressures=[]
    for k in range(3):
        for q in combinations_with_replacement(range(10),k):
            pressures.append(([q.count(i) for i in range(5)],[q.count(i+5) for i in range(5)]))
    def answers(p,r,ban):
        result=set()
        for row in rows:
            if row[0]==ban:continue
            x=[cls[z] for z in row]
            if all(r[i]<=x.count(i)<=cls.count(i)-p[i] for i in range(5)):
                result.add(row)
        return result
    columns=[answers(p,r,f) for p,r in pressures for f in (None,0,1)]
    assert (len(rows),len(pressures),len(columns),sum(map(bool,columns)))==(264,66,198,195)
    groups=[{w for w in rows if w[0]==a and sorted([cls[w[1]],cls[w[2]]])==[i,j]}
        for i,j in combinations_with_replacement(range(1,5),2) for a in (0,1)]
    groups.extend([{w for w in rows if w[0]==a and 1-a in w} for a in (0,1)])
    assert all(g and g in columns for g in groups)
    assert sum(map(len,groups))==len(rows)==len(set.union(*groups))
    assert all(not col or any(g<=col for g in groups) for col in columns)
    b=[None,2,4,7,10];c=[None,3,5,8,11]
    actual=set()
    for y in range(3):
        T=[(a,b[i],c[j]) for i,j in combinations_with_replacement(range(1,5),2) for a in (0,1)]
        T.extend((a,1-a,3) if a<y else (a,2,1-a) for a in (0,1))
        assert set(T)<=set(rows) and all(not col or col.intersection(T) for col in columns)
        assert profile(T)==(2,4+y,6-y,8+y,10-y,12,22)
        actual.add(profile(T))
    assert actual==predicted(2,{0,1},{0,1})
    print("13 slots: 264 matchings, 198 columns, 195 feasible, 22 disjoint forced groups.")
    print("All minimal profiles in A B C AB AC BC ABC order:", sorted(actual))

def direct(m,ZB,ZC):
    # Fix one outside pair per class and one ordering per mixed pair.
    # Enumerate every possible pattern of the exceptional rows.
    # -1 and -2 are distinct canonical outside slots.
    lists=[]
    for a in range(m):
        alt=[(a,b,c) for b in list(ZB)+[-1] for c in list(ZC)+[-2]
             if len({a,b,c})==3 and (b>=0 or c>=0)]
        if alt:lists.append(alt)
    at=set()
    for t in product(*lists):
        nB=len({b for a,b,c in t if b>=0})
        nC=len({c for a,b,c in t if c>=0})
        nAB=sum(b>=0 for a,b,c in t)
        nAC=sum(c>=0 for a,b,c in t)
        nBC=len({(b,c) for a,b,c in t})
        at.add((m,4+nB,4+nC,4*m+nAB,4*m+nAC,10+nBC,10*m+len(t)))
    return minimal(at)

if __name__=='__main__':
    small()
    count=0
    for m in range(2,5):
        for B,C in product(subsets(range(m)),repeat=2):
            assert direct(m,B,C)==predicted(m,B,C)
            count+=1
    print("Exceptional-row enumeration with fixed exterior choices:",count,"pairs of eligibility sets")
