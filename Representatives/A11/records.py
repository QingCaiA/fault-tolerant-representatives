"""All IDs are original. A row has one person, time and vendor, a label set and <=1 fault."""
from dataclasses import dataclass
from itertools import product,combinations
from collections import defaultdict
from hybrid import pack, Outside

@dataclass(frozen=True)
class Row:
    id:int
    p:object
    t:object
    d:object
    tags:frozenset
    name:object=None

@dataclass(frozen=True)
class Plan:
    ids:tuple
    uses:frozenset
    tags:frozenset
    faults:frozenset

def blocks(raw,people):
    """people partitions mandatory persons. Private slots are those seen by only one block."""
    who={p:i for i,P in enumerate(people) for p in P}
    assert len(who)==sum(map(len,people)) and len({r.id for r in raw})==len(raw)
    users=defaultdict(set); by=defaultdict(list)
    for r in raw:
        by[r.p].append(r)
        for e in (('t',r.t),('d',r.d)):users[e].add(who[r.p])
    shared={e for e,A in users.items() if len(A)>1}
    def visit(P,c,t,d):
        if not P:
            occ={('t',x) for x in t}|{('d',x) for x in d}
            yield Plan(tuple(sorted(x.id for x in c)),frozenset(shared&occ),
                       frozenset().union(*(x.tags for x in c)),
                       frozenset(x.name for x in c if x.name is not None))
        else:
            for x in by[P[0]]:
                if x.t not in t and x.d not in d:
                    yield from visit(P[1:],c+[x],t|{x.t},d|{x.d})
    return [list(visit(list(P),[],set(),set())) for P in people]

def verify(raw,people,ids,need,ban):
    mp={r.id:r for r in raw}; rows=[mp[j] for j in ids]
    P=set().union(*people)
    assert {x.p for x in rows}==P
    assert len(rows)==len(P)==len({x.t for x in rows})==len({x.d for x in rows})
    assert set(need)<=set().union(*(x.tags for x in rows)) and not any(x.name in ban for x in rows)
    return True

def profile(x,tags):return x.uses|frozenset(('miss',s) for s in tags-x.tags)
def powers(X):
    x=list(X)
    for k in range(len(x)+1):
        yield from combinations(x,k)

def local_pool(X,tags,pareto=False):
    # Empty frozenset for no ban, a singleton for a fault.
    H=defaultdict(list)
    for x in X:H[profile(x,tags)].append(x)
    if pareto:
        P=[]
        for u,menu in H.items():
            for x in menu:
                if not any(v<=u and y.faults<=x.faults and (v!=u or y.faults!=x.faults or y.ids<x.ids)
                           for v in H for y in H[v]):P.append(x)
        return P
    core={u:frozenset.intersection(*(x.faults for x in H[u])) for u in H}
    P=[]
    for u,menu in H.items():
        lo=[v for v in H if v<u]
        if lo:
            active=frozenset.intersection(*(core[v] for v in lo))-core[u]
            if not active:continue
            check=lambda a: all(any(f not in x.faults for x in a) for f in active)
        else:
            check=lambda a:bool(a) and frozenset.intersection(*(x.faults for x in a))==core[u]
        distinct=list({x.faults:x for x in menu}.values())
        P.extend(next(a for a in powers(distinct) if check(a)))
    return P

def solve(X,need,ban=frozenset(),dense=(),domain=None):
    """Lift local profiles to physical and service slots. Return raw pointers on success.
    dense contains block indices. domain is a set of coordinates, expanded into unit slots.
    """
    menus=[[x for x in b if not (x.faults&ban)] for b in X]
    if any(not b for b in menus):return dict(kind='EMPTY',block=menus.index([]))
    physical=set().union(*(x.uses for b in X for x in b))
    cap={e:1 for e in physical}
    cap.update({('miss',s):len(X)-1 for s in need})
    types=[{profile(x,need):x for x in b} for b in menus]
    floor=[frozenset.intersection(*b.keys()) for b in types]
    for m in floor:
        for e in m:cap[e]-=1
    for e,k in cap.items():
        if k<0:return dict(kind='FLOOR',coordinate=e,gap=-k)
    slots={};n=0
    for e in sorted(cap,key=repr):
        slots[e]=range(n,n+cap[e]);n+=cap[e]
    lookup=[]
    for i,b in enumerate(types):
        raw={u-floor[i]:x for u,x in b.items() if all(cap[e]>0 for e in u-floor[i])}
        m={}
        for u,x in raw.items():
            if any(v<u for v in raw):continue
            for p in product(*(slots[e] for e in u)):m[tuple(sorted(p))]=x
        if not m:return dict(kind='EMPTY_RESIDUAL',block=i)
        lookup.append(m)
    A=[j for j in range(len(X)) if j not in dense]
    D=None if domain is None else {a for e in domain for a in slots.get(e,())}
    ans=pack(n,[set(lookup[i]) for i in A],[set(lookup[i]) for i in dense],D)
    ans['n']=n
    if ans['kind']=='YES':
        ch=dict(zip(A,ans['sparse'])); ch.update(zip(dense,ans['pairs']))
        plan=[lookup[i][ch[i]] for i in range(len(X))]
        ans.update(projections=[x.ids for x in plan],ids=tuple(j for x in plan for j in x.ids))
    return ans

def shortest(X,requests,dense=(),domain=None):
    """Exact, exponential. Only if all required bundled solves return inside the class."""
    from functools import lru_cache
    @lru_cache(None)
    def call(group):
        need=set().union(*(requests[i][0] for i in group))
        ban=set().union(*(requests[i][1] for i in group))
        return solve(X,need,ban,dense,domain)
    @lru_cache(None)
    def dp(active):
        if not active:return ()
        first,*tail=sorted(active)
        ans=None
        for J in powers(tail):
            S=frozenset([first,*J])
            a=call(S)
            if a['kind']!='YES':continue
            r=(a['ids'],)+dp(active-S)
            if ans is None or len(r)<len(ans):ans=r
        return ans
    ok=frozenset(i for i in range(len(requests)) if call(frozenset([i]))['kind']=='YES')
    result=dp(ok)
    assert len(result)==len(set(result))
    return result
