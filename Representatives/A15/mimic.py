"""Terminal labels 0 through t-1. Simple graphs, unweighted edges."""
from functools import lru_cache
from itertools import combinations
def graph(V,E):
    names=sorted(V)
    ix={v:i for i,v in enumerate(names)}
    return names,[(ix[x],ix[y]) for x,y in E if x in ix and y in ix]

def response(V,E,t):
    check=oracle(E,'dp')
    return [int(check(set(V)-{i for i in range(t) if mask>>i&1})) for mask in range(1<<t)]

def oracle(E,backend='blossom'):
    if backend=='blossom':
        from blossom import maximum
        def test(V):
            if len(V)%2:return False
            return 2*len(maximum(V,E))==len(V)
        return test
    if backend!='dp':raise ValueError(backend)
    adj={}
    for a,b in E:
        adj.setdefault(a,set()).add(b)
        adj.setdefault(b,set()).add(a)
    @lru_cache(None)
    def test(V):
        if not V:return True
        if len(V)%2:return False
        x=min(V)
        return any(test(V-{x,y}) for y in adj.get(x,set()) & V)
    return lambda V:test(frozenset(V))

def allocate(left,right,inc):
    """Maximum matching, then alternating reachability from uncovered suppliers."""
    mate={}
    def augment(root):
        parent={root:None}
        queue=[root]
        seen=set()
        for x in queue:
            for p in inc[x]:
                if p in seen:continue
                seen.add(p)
                if p not in mate:
                    while True:
                        mate[p]=x
                        if parent[x] is None:return
                        x,p=parent[x]
                y=mate[p]
                if y not in parent:
                    parent[y]=(x,p)
                    queue.append(y)
    for a in left:
        augment(a)
    pool=set(left)-set(mate.values())
    stack=list(pool)
    direct=set()
    while stack:
        a=stack.pop()
        for p in inc[a]:
            direct.add(p)
            if p not in mate:raise RuntimeError("augmenting path")
            b=mate[p]
            if b not in pool:pool.add(b);stack.append(b)
    keep=sorted(set(left)-pool)
    D=sorted(direct)
    owner=[mate[p] for p in D]
    assert len(keep)+len(D)<=len(right)
    return keep,D,owner

def pieces(c,blocks):
    result=[]
    for n in blocks:
        result.append(set(range(c,c+n)))
        c+=n
    return result

def decimate(t,c,blocks,edges,backend='blossom'):
    """Core 0..c-1 includes terminals 0..t-1. Blocks have only terminal neighbors
    outside themselves. Returns retained blocks, shortcuts and expansion owners.
    Blocks without PM are marked compulsory. More than t of them imply all-no.
    """
    if not 0<=t<=c or any(n<1 for n in blocks):raise ValueError("layout")
    ids=[-1]*c+[i for i,n in enumerate(blocks) for _ in range(n)]
    for u,v in edges:
        if not (0<=u<len(ids) and 0<=v<len(ids) and u!=v and
                (min(u,v)<t or ids[u]==ids[v])):raise ValueError("invalid edge or cut")
    pm=oracle(edges,backend)
    C=pieces(c,blocks)
    P=list(combinations(range(t),2))
    forced=[i for i,W in enumerate(C) if not pm(W)]
    if len(forced)>t:return forced[:t+1],[],[]
    good=sorted(set(range(len(C)))-set(forced))
    inc={i:[p for p in P if pm(C[i]|set(p))] for i in good}
    K,D,F=allocate(good,P,inc)
    return sorted(K+forced),D,F
