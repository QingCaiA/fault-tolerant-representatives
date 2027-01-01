"""Zero-cost unit slots. A request is checked from local menus, never complete plans.
Slots are ints. Each sparse menu is a nonempty family of sorted tuples (rank 0,1,2).
Each dense graph is a set of sorted edges on the same domain. Outside != NO.
"""
from itertools import combinations, permutations
from collections import deque

class Outside(ValueError): pass

def require(b, why):
    if not b: raise Outside(why)

def edge(a,b): return (min(a,b),max(a,b))

def parts(V,G,dense):
    # Connected components of nonedges. Each clique is a capacity-one class.
    V=set(V)
    require(set(G)<=set(combinations(sorted(V),2)), 'bad pairs')
    bag={x:{y for y in V if x!=y and edge(x,y) not in G} for x in V}
    groups=[]
    while V:
        s=min(V); seen={s}; q=[s]
        for a in q:
            for b in sorted(bag[a]-seen):
                seen.add(b); q.append(b)
        V-=seen
        if all(len(bag[a])==len(seen)-1 for a in seen):
            groups.append(tuple(sorted(seen)))
        else:
            R=bag[s]; L=seen-R
            require(dense and all(bag[a]==R for a in L) and all(bag[a]==L for a in R),
                    'nonedges violate clique/biclique test')
            groups.extend((x,) for x in sorted(seen))
    return sorted(groups)

def sparse_classes(menu):
    k=len(min(menu))
    require(all(len(e)==k and tuple(sorted(set(e)))==e for e in menu) and k<=2,'rank')
    V=set().union(*menu)
    return k, (parts(V,menu,False) if k==2 else [tuple(sorted(V))] if k else [])

class Net:
    def __init__(self):
        self.res={}; self.arc={}
    def add(self,a,b,k):
        assert (a,b) not in self.arc and (b,a) not in self.arc
        self.res.setdefault(a,{})[b]=k
        self.res.setdefault(b,{})[a]=0
        self.arc[a,b]=k
    def search(self,s,stop=None):
        prev={s:None}; q=deque([s])
        while q:
            a=q.popleft()
            if a==stop: break
            for b,k in self.res[a].items():
                if k and b not in prev: prev[b]=a; q.append(b)
        return prev
    def flip(self,P,t):
        trace=[t]
        while P[t] is not None:
            a=P[t]; assert self.res[a][t]>0
            self.res[a][t]-=1; self.res[t][a]+=1; t=a; trace.append(t)
        return trace[::-1]

def local_repair(state,G,idx,move=None):
    idx=sorted(set(idx)); old=[x for i in idx for x in state[i]]
    if move:
        a,z=move; old[old.index(a)]=z
    for p in permutations(old):
        E=list(zip(p[::2],p[1::2]))
        if all(e in G[i] for i,e in zip(idx,E)):
            r=state[:]
            for i,e in zip(idx,E): r[i]=e
            return r

def parity(state,G):
    t=sorted(x for pair in state for x in pair); d=len(G)
    if d<=2:
        from itertools import product
        candidates=({t[0]:0,**dict(zip(t[1:],p))} for p in product((0,1),repeat=len(t)-1))
    else:
        candidates=({t[0]:0,**{y:h^int((t[0],y) not in G[0]) for y in t[1:]}} for h in (0,1))
    for b in candidates:
        options=[{b[u]^b[v] for u,v in combinations(t,2) if (u,v) in g} for g in G]
        if any(len(S)>1 for S in options):continue
        h=[next(iter(S),0) for S in options]
        if (sum(h)-sum(b.values()))%2==0 and set() in options: h[options.index(set())]=1
        if (sum(h)-sum(b.values()))%2:
            if d>=3:
                assert all(((u,v) in G[i])==(b[u]^b[v]==h[i])
                           for i in range(d) for u,v in combinations(t,2))
            return b,h
    raise AssertionError("no parity certificate")

def pack(n,ordinary,G=(),domain=None):
    V=set(range(n)); D=V if domain is None else set(domain)
    require(D<=V,'domain')
    if any(not m for m in ordinary):return dict(kind='EMPTY',block=next(i for i,m in enumerate(ordinary) if not m))
    require(all(set(e)<=V for menu in ordinary for e in menu),'indices')
    S=[sparse_classes(m) for m in ordinary]
    k=len(S); d=len(G)
    W=[(2,parts(D,g,True)) for g in G]
    req=sum(r for r,_ in S)+2*d
    # An explicit dummy takes all unused slots. Saturate, including the dummy.
    spare=max(0,n-req)
    sparse=S+[(spare,[tuple(range(n))] if spare else [])]
    blocks=sparse+W; goal=req+spare
    f=Net(); s='src'; t='sink'
    for j,(r,classes) in enumerate(blocks):
        f.add(s,('b',j),r)
        for l,C in enumerate(classes):
            c=('c',j,l); f.add(('b',j),c,spare if j==k else 1)
            for a in C: f.add(c,('v',a),goal+1)
    for x in range(n):f.add(('v',x),t,1)
    for value in range(goal):
        P=f.search(s,t)
        if t not in P:
            cut=sum(w for (a,b),w in f.arc.items() if a in P and b not in P)
            assert cut==value
            return dict(kind='CUT',source=list(P),flow=value,goal=goal,gap=goal-cut)
        f.flip(P,t)
    def get(j):
        return tuple(sorted(a for l,C in enumerate(blocks[j][1]) for a in C if f.res['v',a]['c',j,l]))
    def yes(H,**info):
        taken=[get(j) for j in range(k)]
        assert all(a in m for a,m in zip(taken,ordinary))
        assert all(a in g for a,g in zip(H,G))
        assert len(set().union(*taken,*H))==req
        return dict(kind='YES',sparse=taken,pairs=H,**info)
    H=[get(k+1+j) for j in range(d)]
    original=H[:]
    def bad():return [j for j in range(d) if H[j] not in G[j]]
    def weak(j,e):return all(not set(e)<=set(C) for C in W[j][1])
    while len(bad())>=2:
        i,j=bad()[:2]; x,y=H[i]; a,b=H[j]
        if edge(x,a) not in G[i]:x,y=y,x
        H[i]=edge(x,a); H[j]=edge(y,b)
        assert H[i] in G[i] and weak(j,H[j])
    if not bad():return yes(H,initial=original)
    l=bad()[0]
    for others in combinations([j for j in range(d) if j!=l],min(2,d-1)):
        r=local_repair(H,G,[l,*others])
        if r:return yes(r,merged=H,move=None,edit=sum(a!=b for a,b in zip(r,H)))
    colors,modes=parity(H,G)
    T=set(colors); owner={x:j for j,e in enumerate(H) for x in e}
    # Delete source/sink and dense nodes. Reachability from z gives every possible x.
    allowed={a for a in f.res if isinstance(a,tuple) and (a[0]=='v' or a[1]<=k)}
    f.res={a:{b:v for b,v in f.res[a].items() if b in allowed} for a in allowed}
    moves=[]
    for z in sorted(D-T):
        P=f.search(('v',z))
        for x in sorted(T):
            if ('v',x) not in P:continue
            moves.append((x,z))
            for i,g in enumerate(G):
                if all(edge(x,y) in g or edge(z,y) not in g for y in T-{x}):continue
                J={l,owner[x],i}
                if d<=2:J=set(range(d))
                if len(J)==1 and d>=2:J.add(next(j for j in range(d) if j!=l))
                r=local_repair(H,G,J,(x,z))
                assert r, ("local theorem failed",H,G,x,z,i)
                path=f.flip(P,('v',x))
                return yes(r,merged=H,move=(x,z),path=path,edit=sum(a!=b for a,b in zip(r,H)))
    return dict(kind='PARITY',merged=H,colors=colors,modes=modes,moves=moves,
                sparse=[get(j) for j in range(k)],dummy=get(k))

def verify_parity(n,menus,G,D,res):
    """Independent certificate check. Verify reachability by rebuilding residual arcs."""
    assert res['kind']=='PARITY'
    F=res['sparse']+[res['dummy']]; H=res['merged']
    assert len(F)==len(menus)+1 and all(a in m for a,m in zip(F,menus))
    assert sorted(x for e in F+H for x in e)==list(range(n))
    b=res['colors']; h=res['modes']; T=set(b)
    assert T==set().union(*H)<=set(D) and len(h)==len(G)==len(H) and len(T)==2*len(G)
    assert (sum(h)-sum(b.values()))%2
    for g,m in zip(G,h):
        parts(D,g,True)
        assert all(e not in g or (b[e[0]]^b[e[1]])==m for e in combinations(sorted(T),2))
    # Use the exchange arcs of each actual matroid base (plus dummy).
    arcs={x:set() for x in range(n)}
    for j,E in enumerate(F):
        if j<len(menus):sparse_classes(menus[j])
        for x in E:
            for y in set(range(n))-set(E):
                if j==len(menus) or tuple(sorted(set(E)-{x}|{y})) in menus[j]:arcs[x].add(y)
    moves=set()
    for z in set(D)-T:
        reach={z}; q=[z]
        for a in q:
            for y in arcs[a]-reach:q.append(y); reach.add(y)
        for x in T&reach:
            moves.add((x,z))
            assert all(edge(x,y) in g or edge(z,y) not in g for g in G for y in T-{x})
    assert moves==set(res['moves'])
    return True
