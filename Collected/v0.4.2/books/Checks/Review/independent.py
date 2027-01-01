"""Independent finite checks for the 0.4 epilogue. Python 3.11+, standard library.
No book modules, generated witnesses or recorded expected program output are read.
Run python -B independent.py. The assertions are part of the checks."""
from itertools import product,combinations,chain
from collections import Counter,defaultdict
from functools import lru_cache
from math import prod,gcd
import json
if not __debug__:raise RuntimeError("Do not disable assertions")
def subsets(S):
    return chain.from_iterable(combinations(S,k) for k in range(1,len(S)+1))
def blocks(values):
    g=defaultdict(list)
    for i,key in enumerate(values):g[key].append(i)
    return tuple(tuple(v) for v in g.values())
def maps(seen):
    # Complementing all outputs of a binary station preserves the partition.
    tags=list(dict.fromkeys(seen))
    for tail in product((0,1),repeat=len(tags)-1):
        a=dict(zip(tags,(0,)+tail))
        yield tuple(a[x] for x in seen)
def viable_codes(W,L,R,K,slow,raw=False):
    names=sorted(set.union(*map(set,W)))
    @lru_cache(None)
    def clear(group,s):
        if len(group)<=1:return True
        if len(group)>2**s:return False
        return any(clear(tuple(i for i in group if z in W[i]),s-1) and
                   clear(tuple(i for i in group if z not in W[i]),s-1)
                   for z in names if len({z in W[i] for i in group})==2)
    codes=[]
    for l,r in product(maps(L),maps(R)):
        for priv in product(range(K), repeat=len(W)):
            g=blocks(zip(l,r,priv))
            if all(clear(b,slow) for b in g):
                codes.append((l,r,priv,g))
    return codes if raw else set(z[-1] for z in codes)
def walk(E):
    reach={u:{u} for u in E}
    yes=[]
    for j in range(1,7):
        reach={u:{w for v in a for w in E[v]} for u,a in reach.items()}
        yes.append(any(u in s for u,s in reach.items()))
    live=set(E);h=0
    while live:
        nxt={u for u in live if live&E[u]}
        if nxt==live:return yes,'infinite'
        live=nxt;h+=1
    return yes,h
def trial(W,S,partitions,fast):
    """Raw rows use a direct condition on permitted common orders. The second
    algorithm selects representatives in each source and recurses on type sets.
    Fast budget 0 or 1. No hypothesis on costs, only time transitions are tested."""
    X=sorted(set.union(*map(set,W)))
    U=[None]+X
    all_types=sorted(set(W),key=lambda y:tuple(sorted(y)))
    ids={w:tuple(j for j in S if W[j]==w) for w in all_types}
    rowsets=[a for a in subsets(S) if all(any(z not in W[i] for i in a) for z in U)]
    @lru_cache(None)
    def direct(group,target):
        for ban in U:
            legal=[{j for j in target if ban not in W[j] and W[i].isdisjoint(W[j])} for i in group]
            if set.intersection(*legal):continue
            if not fast:return False
            if not any(all(set.intersection(*(legal[q] for q,i in enumerate(group) if (z in W[i])==truth))
                        for truth in (False,True)) for z in X if len({z in W[i] for i in group})==2):return False
        return True
    raw={}
    for a in rowsets:
        ps={tuple(t for g in p if (t:=tuple(i for i in g if i in a))) for p in partitions}
        raw[a]={b for b in rowsets if any(all(direct(t,b) for t in q) for q in ps)}
    vertices=[frozenset(a) for a in subsets(tuple(dict.fromkeys(W[i] for i in S))) if not set.intersection(*map(set,a))]
    @lru_cache(None)
    def rec(G,T,ban,budget):
        if any(ban not in v and all(not v&w for w in G) for v in T):return True
        if not budget:return False
        for z in X:
            a=frozenset(w for w in G if z in w)
            if a and G-a and rec(a,T,ban,budget-1) and rec(G-a,T,ban,budget-1):return True
        return False
    typ={}
    for I in vertices:
        schemes=set()
        for pick in product(*(ids[w] for w in I)):
            for p in partitions:
                schemes.add(frozenset(frozenset(W[i] for i in b if i in pick) for b in p if set(b)&set(pick)))
        typ[I]={J for J in vertices if any(all(rec(G,J,u,fast) for G in scheme for u in U) for scheme in schemes)}
    def image(a):return frozenset(W[i] for i in a)
    projected={a:set() for a in typ}
    for a in raw:
        for b in raw[a]:projected[image(a)].add(image(b))
    assert projected==typ
    assert walk(raw)==walk(typ)
    return typ,walk(typ),sum(map(len,raw.values()))
def five():
    W=tuple(frozenset(w) for w in 'abcab')
    cost=(1,1,1,4,4)
    supports=[]
    for S in subsets(range(5)):
        if len(S)>3 or set(W[i] for i in S)!=set(W):continue
        weights={i:W.count(W[i]) for i in S}
        def test(I,y,z):
            return [i for i in I if not W[i]&y and z not in W[i]]
        n=0
        for y,z in product((frozenset(),*W),[None,'a','b','c']):
            x=test(range(5),y,z);t=test(S,y,z)
            n+=int(len(x)==sum(weights[i] for i in t) and min(cost[i] for i in t)==min(cost[i] for i in x))
        if n==24:supports.append(S)
    assert supports==[(0,1,2)]
    out={}
    for L in ['uvwxx','uvwxw']:
        for K,f in [(1,0),(2,0),(1,1)]:
            codes=viable_codes(W,L,'00100',K,1,True)
            e,(win,h),n=trial(W,(0,1,2),set(z[-1] for z in codes),f)
            exp=2 if (L,K,f)==('uvwxx',1,0) else 'infinite'
            assert h==exp and all(t==(exp=='infinite') for t in win)
            out[L+f'/K{K}f{f}']={'maps_mod_station_complement':len(codes),'edges':n,'horizon':h}
    good=({0,1},{0,2},{0,3});bad=({0,1},{0,2},{1,2})
    assert [len(a&b) for a,b in combinations(good,2)]==[len(a&b) for a,b in combinations(bad,2)]==[1,1,1]
    assert set.intersection(*good)=={0} and not set.intersection(*bad)
    return out
def nine():
    w=[{i} for i in range(8)]
    for a,b in combinations(range(8),2):
        if a//4==b//4 or a%4==b%4:
            z=10+8*a+b;w[a].add(z);w[b].add(z)
    W=tuple(map(frozenset,w+[w[0]]))
    assert len(set.union(*w))==24
    nxt=[{j for j in range(8) if not W[i]&W[j]} for i in range(8)]
    X=set.union(*w)
    for g in nxt:
        assert len(g)==3
        assert all(any({j for j in g if z not in W[j]}=={v} for z in X) for v in g)
    assert all(any(all(z in W[i] for i in a&b) for z in X) for a,b in combinations(nxt,2))
    # From either side, enumerate admissible station functions modulo bit flips.
    codes=viable_codes(W,'xxyzxyyzy','011001010',1,2,True)
    def ids(I):
        return {j for j,(_,_,_,g) in enumerate(codes) if all(len(I&set(a))<=1 for a in g)}
    A=ids({0,1,2,3});B=ids({4,5,6,7});alt=ids({8,1,2,3})
    assert A and B and not A&B and alt&B
    C={0,1,2,3};T={4,5,6,7}
    for i in range(8):
        assert set.union(*(nxt[j] for j in nxt[i]))==(C if i<4 else T)
    for release in [False,True]:
        for bad in [False,True]:
            u=set(range(8));P1={0,1,5,6};P2={0,2,4,6};F3={4,5}
            P3=F3|({1,2} if bad else {0,3})
            static=[sorted(set.intersection(P1,P2,t)) for t in [P3,P3 if release else F3]]
            assert static==([[],[]] if bad else [[0],[0] if release else []])
    return {'admissible_maps_mod_flips':len(codes),'fixed_original':len(A&B),'fixed_relaxed':len(alt&B),'first_side_maps':sorted(A),'second_side_maps':sorted(B)}
def sweep():
    count=Counter()
    # Exhaust all pairs of binary-record partitions (up to complementation)
    # on the indicated four original IDs. Test every nonempty stored subset.
    for clusters in [('a','b','c','a'),('a','ab','c','b'),('','a','b',''),('ab','bc','ac','')]:
        W=tuple(map(frozenset,clusters))
        cache={}
        for L,R in product(maps(range(4)),repeat=2):
            for K,s in [(1,0),(1,1),(1,2),(2,1)]:
                codes=frozenset(viable_codes(W,L,R,K,s))
                for f in (0,1):
                    for S in subsets(range(4)):
                        k=(S,codes,f)
                        if k not in cache:
                            cache[k]=trial(W,S,codes,f)
                            count['distinct_problems_by_partitions']+=1
                        E,(win,h),ne=cache[k]
                        count['inputs']+=1
                        count['has_initial_domain']+=int(bool(E))
                        count['has_valid_archive']+=int(bool(codes))
                        count['indefinite']+=int(h=='infinite')
                        count['period_comparisons_1_to_6']+=6
    # Nontrivial truncation with D=3, four distinguishable rows of type a.
    W=tuple(map(frozenset,'aaaabc'));n=0
    for b,c in product(range(4),repeat=2):
        L=[0,0,1,1,b//2,c//2];R=[0,1,0,1,b%2,c%2]
        for f in (0,1):
            codes=viable_codes(W,L,R,1,2)
            a,_,_=trial(W,tuple(range(6)),codes,f)
            for omit in range(4):
                x,_,_=trial(W,tuple(i for i in range(6) if i!=omit),codes,f)
                assert a==x
                n+=1
    count['one_row_trim_comparisons']=n
    return dict(count)
if __name__=='__main__':
    print(json.dumps({'five':five(),'nine':nine(),'sweep':sweep()},indent=2))
