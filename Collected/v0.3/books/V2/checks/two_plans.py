"""Finite controls for Sections 9 and 10. Python 3.11, no dependencies."""
from itertools import combinations, product, permutations
if not __debug__:
    raise RuntimeError('Use Python without optimization')

def matchings(lists):
    """Enumerate injections in order of the workers."""
    n=len(lists)
    order=sorted(range(n),key=lambda j: len(lists[j]))
    slots=[None]*n
    used=set()
    def rec(i):
        if i==n:
            yield tuple(slots)
            return
        j=order[i]
        for s in lists[j]:
            if s not in used:
                slots[j]=s
                used.add(s)
                yield from rec(i+1)
                used.remove(s)
    yield from rec(0)

def f_or_g(bits,succ,ban):
    # Fixed lock choices consume the complementary slots.
    T=[0,2,4]; F=[1,3,5]; D=[6,7,8]; U,V=9,11
    lists=[[F[i] if b else T[i]] for i,b in enumerate(bits)]
    lists += [[D[i]]+([] if ban=='g' else [T[i],F[succ[i]]]) for i in range(3)]
    extra=[[U,D[0]],[U,U+1],[U+1],[V],[V,D[1]],[V,D[2]]]
    for s,t in zip(T+F,extra):
        lists.append(t+([] if ban=='f' else [s]))
    return list(matchings(lists))

def private(bits,succ):
    T=[0,2,4]; F=[1,3,5]; U=6; V=[7,8,9]
    locks=[[F[i] if b else T[i]] for i,b in enumerate(bits)]
    # Workers Z1..3 A1..3 B1..3 W1..3 H
    others=[[T[i],F[succ[i]]] for i in range(3)]
    others+=[[x,U] for x in T]+[[x,y] for x,y in zip(F,V)]+[[y] for y in V]+[V]
    for d,(i,j) in enumerate(zip((0,1,2,4,9,10),(3,5,6,7,8,11)),10):
        others[i]=others[i]+[d];others[j]=others[j]+[d]
    return list(matchings(locks+others))

def disjoint_unlocked(m,n):
    return all(x!=y for x,y in zip(m[3:],n[3:]))

def run_locks():
    bits=list(product(range(2),repeat=3))
    for succ in permutations(range(3)):
        free=[]
        for b in bits:
            same=all(b[i]==b[j] for i,j in enumerate(succ))
            assert len(f_or_g(b,succ,'f'))==int(same)
            assert len(f_or_g(b,succ,'g'))==int(sum(b)==1)
            rows=private(b,succ)
            pair=any(disjoint_unlocked(a,c) for a,c in combinations(rows,2))
            assert pair==(same and sum(b)==1)
            free+=rows
        assert any(disjoint_unlocked(a,c) for a,c in combinations(free,2))
    print('Single clause: 6 occurrence permutations x 8 locked words verified in both gadgets.')

def inspect(edges,marks):
    rows=[frozenset(e) for e in combinations(range(len(edges)),3)
          if all(len({edges[i][s] for i in e})==3 for s in [0,1])]
    labels=[{'z' if x in marks else x for x in r} for r in rows]
    assert not set.intersection(*labels)
    pairs=[(a,b) for a,b in combinations(range(len(rows)),2) if rows[a].isdisjoint(rows[b])]
    ok=[(rows[a],rows[b]) for a,b in pairs if labels[a].isdisjoint(labels[b])]
    return len(rows),len(pairs),len(ok)

def run_examples():
    E=[(0,0),(0,1),(1,0),(1,2),(2,0),(2,1),(2,2)]
    assert inspect(E,{0,6})==(3,1,0)
    assert inspect(E,{0,2})==(3,1,0)
    E.insert(3,(1,1))
    assert inspect(E,{0,4})==(4,2,1)
    print('Two marked-edge examples and a common-endpoint control verified.')

def verify_switch():
    # New internal vertices are h,b,u,v with parent incident to h.
    cycle=[('h','u'),('h','v'),('b','u'),('b','v')]
    completions={}
    for flags in product(range(2),repeat=3):
        endpoints={x for x,y in zip('huv',flags) if y}
        target=set('hbuv')-endpoints
        r=[set(c) for k in range(3) for c in combinations(cycle,k)
           if len(target)==2*k and {x for t in c for x in t}==target]
        assert bool(r)==(flags[0]==sum(flags[1:]))
        if r:completions[flags]=r
    for x,y in product(completions,repeat=2):
        if x[0]+y[0]<=1:
            assert any(not a&b for a,b in product(completions[x],completions[y]))
    print('Four-vertex degree reduction: all local patterns and disjoint two-row lifts checked.')

if __name__=='__main__':
    run_locks();run_examples();verify_switch()
