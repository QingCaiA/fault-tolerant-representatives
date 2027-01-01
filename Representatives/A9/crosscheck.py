"""Exhaustive labelled component-pattern tests for the two polynomial subproblems."""
from tight import pack, SIDES, check_pair, save
from small import decide, support
from audit import raw_differences, raw_pair
from itertools import combinations, product
from collections import Counter
from pathlib import Path
import random,sys

def test(G,q,count):
    D=raw_differences(G,q)
    n=len(G['b'])
    good={tuple(i for i,x in enumerate(d) if x) for d in D if any(d)}
    sol=decide(G,q)
    tag=sol['status']
    count.update(graphs=1,**{tag:1})
    if tag=='yes':
        assert raw_pair(G,sol['pair'],q) in D
    if tag=='no':assert not good
    for bits in product((0,1),repeat=n):
        S=tuple(i for i,v in enumerate(bits) if v)
        r=support(G,q,S)
        assert r['status'] in ('yes','no') and (r['status']=='yes')==(S in good)
        if r['status']=='yes':
            d=raw_pair(G,r['pair'],q)
            assert d in D and tuple(i for i,x in enumerate(d) if x)==S
        count.update(supports=1,success=int(S in good))

def patterns(q):
    # Every labelled q-regular loopless multigraph on four vertices.
    for a in range(q+1):
        for b in range(q+1-a):
            c=q-a-b
            yield [e for e,w in zip(combinations(range(4),2),(a,b,c,c,b,a)) for _ in range(w)]

def small_parts(q,rng):
    raw={s:[] for s in SIDES}
    for s in SIDES:
        order=list(range(8))
        rng.shuffle(order)
        if q%2==0 and rng.randrange(2):
            for j in (0,3):raw[s].extend(list(combinations(order[j:j+3],2))*(q//2))
            raw[s].extend([tuple(order[6:])]*q)
        else:
            for j in range(0,8,2):
                raw[s].extend([tuple(order[j:j+2])]*q)
    return pack(raw,8,q)

def run(out):
    if not __debug__: raise RuntimeError('need assertions')
    A=Counter()
    for q in range(2,7):
        for u,v in product(list(patterns(q)),repeat=2):
            test(pack({'L':u,'R':v},4,q),q,A)
    rng=random.Random(20270101)
    B=Counter()
    for q in (3,4,5,6):
        for _ in range(15):
            test(small_parts(q,rng),q,B)
    assert not B['outside_domain']
    C=Counter()
    for _ in range(160):
        raw={s:[] for s in SIDES}
        for _ in range(6):
            order=list(range(4))
            rng.shuffle(order)
            for j in (0,2):raw[rng.choice(SIDES)].append(tuple(order[j:j+2]))
        test(pack(raw,4,3),3,C)
    results={'regular4':dict(A),'regular8':dict(B),'mixed4':dict(C)}
    print(results)
    save(out,results)

if __name__=='__main__':
    run(Path(sys.argv[1]))
