"""Volume II, Section 10. Check the three-cycle example and small bipartite graphs.

Run with Python 3.11 or newer, without -O. No input files or packages required.
"""
from itertools import combinations,permutations,product
from collections import Counter

def cycles():
    def matching(word):
        return {(k,i,i^int(bit)) for k,bit in enumerate(word) for i in (0,1)}
    def name(edge):
        k,i,j=edge
        return 'z' if k==0 and i!=j else edge
    def survives(words):
        return not set.intersection(*[{name(e) for e in matching(w)} for w in words])
    chosen=('000','011','101')
    edges=set.union(*(matching(w) for w in chosen))
    assert all(sum(e[:2]==p for e in edges)==2 for p in product(range(3),(0,1)))
    assert survives(chosen) and not any(survives(pair) for pair in combinations(chosen,2))
    assert matching('111')<=edges and survives(('000','111'))
    print('Three cycles: 3 original rows survive. No pair survives. Reassembled pair 000,111 works.')

def graphs(n):
    # Bit i*n+j represents the edge (i,j). Keep the worker and slot labels.
    b=[1<<i for i in range(n*n)]
    rows=[sum(b[n*i+j] for i,j in enumerate(p)) for p in permutations(range(n))]
    two={m|a for m,a in combinations(rows,2) if not m&a}
    count=Counter()
    for G in range(1<<(n*n)):
        # A vertex of degree at most one cannot satisfy the promises.
        if any((G&mask).bit_count()<2 for mask in row_col[n]):continue
        ms=[m for m in rows if G&m==m]
        if not ms: continue
        shared=ms[0]
        for m in ms[1:]: shared&=m
        if shared:continue
        factors=[q for q in two if G&q==q]
        partners={m for m in ms if any(not m&a for a in ms)}
        for e,f in combinations((a for a in b if a&G),2):
            z=e|f
            small=[m for m in ms if not m&z]
            if not small: continue
            count['promised pairs']+=1
            # Compare the definition using names with the two-graph formulation.
            feasible=any(not (A&B) and not ((A&z) and (B&z)) for A,B in combinations(ms,2))
            assert feasible==any(m in partners for m in small)
            count['yes']+=int(feasible)
            if any(z&u==z for u in row_col[n]):
                count['shared endpoint']+=1
                assert feasible==any(x&z!=z for x in factors)
    print('Side order',n,dict(count))

if __name__=='__main__':
    if not __debug__: raise SystemExit('Assertions required')
    cycles()
    row_col={n:[sum(1<<(i*n+j) for j in range(n)) for i in range(n)]+
                [sum(1<<(i*n+j) for i in range(n)) for j in range(n)]
             for n in (2,3,4)}
    for n in (2,3,4):graphs(n)
