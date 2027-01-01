"""Controls for Proposition II.13.1 and the key-count step of Theorem E.7."""
from itertools import product,permutations,combinations
from functools import lru_cache
from pathlib import Path
from collections import Counter
if not __debug__:raise RuntimeError('Enable assertions')
def graph(lengths):
    base=0
    alternatives=[]
    for length in lengths:
        for i in range(length):
            alternatives.append((base+i,base+(i+1)%length))
        base+=length
    rows=[r for r in product(*alternatives) if len(set(r))==base]
    assert len(rows)==2**len(lengths)
    def price(row):return sum(i!=v for i,v in enumerate(row))
    failures=[None]+[(i,j) for i,adj in enumerate(alternatives) for j in adj]
    winners=set()
    for failure in failures:
        feasible=[r for r in rows if failure is None or r[failure[0]]!=failure[1]]
        best=min(map(price,feasible))
        opt=[r for r in feasible if price(r)==best]
        assert len(opt)==1
        winners.add(opt[0])
    assert len(winners)==1+len(lengths)
    assert all(i!=j for i,j in enumerate(rows[-1]))
    return len(failures)
num=[graph(g) for n in range(1,5) for g in product((2,3,4),repeat=n)]
print('Degree two:',len(num),'graphs,',sum(num),'states, including normal operation')
def distributions(n,b):
    if b==1:
        yield (n,)
    else:
        for a in range(n+1):
            for x in distributions(n-a,b-1):yield (a,)+x
cases=0
for d in range(1,13):
    for f in range(d+1):
        b=(d+f)//(f+1)
        assert (b-1)*(f+1)<d<=b*(f+1)
        for load in distributions(d-1,b):
            assert min(load)<=f
            cases+=1
print('Key loads:',cases,'cases with d_T from 1 to 12')
@lru_cache(None)
def tree(group):
    if len(group)==1:return group[0]
    q=(group[0]^group[1]).bit_length()-1
    lo=tuple(x for x in group if not x>>q&1)
    hi=tuple(x for x in group if x>>q&1)
    assert lo and hi
    return q,tree(lo),tree(hi)
lookups=0
for n in range(1,9):
    for g in combinations(range(8),n):
        for x in g:
            t=tree(g)
            depth=0
            while isinstance(t,tuple):
                t=t[1+(x>>t[0]&1)]
                depth+=1
            assert t==x and depth<n
            lookups+=1
print('Bitmaps: 255 nonempty subsets of three-bit words,',lookups,'decodes')
print('PASS: whole plans, candidate loads and probe depth. Finite controls only.')
