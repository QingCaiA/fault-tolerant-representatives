"""Construct a short table for any supplied multicover of length >=6.
Rows are indexed by (original class, original row number), both zero based.
Only the designated first three reserves are used. All inputs are finite.
"""
from itertools import combinations
def require(b,msg):
    if not b: raise ValueError(msg)
def normalized(groups):
    G=[[frozenset(r) for r in g] for g in groups]
    for g in G:
        require(len(g)>=3 and all(1<=len(r)<=3 for r in g),'empty, excessive rank or missing reserve')
        require(all(not a&b for a,b in combinations(g[:3],2)),'overlapping reserves')
    return G
def subsets2(pool,d):
    yield ()
    if d>=1:
        for x in pool:yield (x,)
    if d>=2:yield from combinations(pool,2)
def options(G):
    pool=list(set().union(*(r for g in G for r in g[:3])))
    bans=list(combinations(pool,2))
    result=[]
    for g in G:
        out=[]
        for k in [1,2,3]:
            for idx in combinations(range(3),k):
                kill=sum(1<<i for i,(x,y) in enumerate(bans) if all(x in g[j] or y in g[j] for j in idx))
                out.append((idx,g[idx[0]] if k==1 else frozenset(),kill))
        result.append(out)
    return result
def save(G,h):
    """Find any feasible subset-test table saving at least h. Return None on exhaustion."""
    opts=options(G)
    def go(i,need,one,seen,twice):
        if need<=0:return [(0,1,2)]*(len(G)-i)
        if need>2*(len(G)-i):return None
        for idx,s,w in opts[i]:
            if s&one or w&twice:continue
            r=go(i+1,need+len(idx)-3,one|s,seen|w,twice|(seen&w))
            if r is not None:return [idx]+r
        return None
    return go(0,h,frozenset(),0,0)
def covers(G,columns,table):
    for E,d in columns:
        eligible=[G[p][j] for p,j in table if p in E]
        for Q in subsets2(set().union(*eligible),d):
            if not any(s.isdisjoint(Q) for s in eligible):return False
    return True
def choose(groups,columns,positions):
    """Use each column (collection of allowed class numbers, budget 0..2).
    The supplied cover may repeat classes. It need not be optimal.
    """
    G=normalized(groups)
    C=[(frozenset(E),d) for E,d in columns]
    P=list(positions)
    require(len(P)>=6 and all(0<=p<len(G) for p in P),'cover must contain at least six class indices')
    for E,d in C:
        require(d in range(3) and E<=set(range(len(G))) and sum(p in E for p in P)>d,'invalid column or cover')
    plan=save([G[p] for p in P[:6]],5)
    if plan is None:raise RuntimeError('counterexample to Six')
    T=sorted({(p,j) for p,idx in zip(P,plan+[(0,1,2)]*(len(P)-6)) for j in idx})
    require(len(T)<=3*len(P)-5 and covers(G,C,T),'restoration failed')
    return T
