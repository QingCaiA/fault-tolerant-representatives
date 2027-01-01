"""Finite undirected multigraph, labelled edges, no loops. Standard library.
All paths are lists of triples (item, more_space_here, less_space_here).
The item may be replaced at fixed slots as soon as its group is called.
"""
from collections import defaultdict, Counter, deque
from itertools import chain

def rev(p):
    return [(i,y,x) for i,x,y in reversed(p)]

def insert_graph(edges):
    adj=defaultdict(dict)
    for i,(x,y) in edges.items():
        if x==y:raise ValueError('loops should be handled directly')
        adj[x][i]=y
        adj[y][i]=x
    return adj

def take(adj,p):
    for i,x,y in p:
        z=adj[x].pop(i)
        w=adj[y].pop(i)
        if (y,x)!=(z,w):raise ValueError('bad route')

def cycle(adj,h):
    # A shortest alternate path between the ends of some edge.
    if h<2:return None
    for x in adj:
        for i,y in adj[x].items():
            back={y:None}
            q=deque([(y,0)])
            while q:
                u,t=q.popleft()
                if t>=h-1:break
                for j,v in adj[u].items():
                    if j==i or v in back:continue
                    back[v]=(j,u,v)
                    if v==x:
                        L=[]
                        while v!=y:
                            L.append(back[v])
                            v=back[v][1]
                        return [(i,x,y)]+L[::-1]
                    q.append((v,t+1))
    return None

def traces(adj):
    def one(v):
        p=[]
        while adj[v]:
            i,w=next(iter(adj[v].items()))
            take(adj,[(i,v,w)])
            p.append((i,v,w))
            v=w
        return p
    T=[]
    for v in adj:
        if len(adj[v])%2:T.append(one(v))
    for v in adj:
        while adj[v]:T.append(one(v))
    return T

def match(options):
    # BFS alternating paths, no recursion. Payloads remember the actual cut.
    left={};right={}
    for z in options:
        q=deque([z]); via={};seen={z}
        end=None
        while q and end is None:
            u=q.popleft()
            for r in options[u]:
                if r in via:continue
                via[r]=u
                if r not in right:
                    end=r
                    break
                v=right[r]
                if v not in seen:
                    q.append(v)
                    seen.add(v)
        if end is None:raise ValueError('no distinct representatives')
        while end is not None:
            u=via[end]
            prev=left.get(u)
            left[u]=end
            right[end]=u
            end=prev
    return {z:options[z][r] for z,r in left.items()}

def splice(T,V,odd,L,stats):
    """Select at least two cuts on each long trace. A cut on an odd
    vertex joins its original terminal piece to an interior piece."""
    # Each resource is a class of one or two vertices.
    resource={}
    def group(vs):
        i=len(resource)
        for v in vs:
            if v in resource:raise ValueError('overlap')
            resource[v]=i
    even=[v for v in V if v not in odd]
    # If there is an unmatched even vertex it may not be used as a cut.
    # Pair the last one with no other vertex and exclude it from the options.
    banned=set(even[-1:] if len(even)%2 else [])
    for j in range(0,len(even),2):group(even[j:j+2])
    for p in T:
        x=p[0][1]; y=p[-1][2]
        if x!=y:
            if len(p)<2*L:group([x,y])
            else:group([x]);group([y])
    if set(resource)!=set(V):raise ValueError('endpoints')
    opt={}
    for j,p in enumerate(T):
        if len(p)<2*L:continue
        m=len(p)//L
        for a in range(m):
            stop=(a+1)*L if a+1<m else len(p)
            opt[j,a]={resource[p[i][1]]:i for i in range(a*L+1,stop) if p[i][1] not in banned}
    chosen=match(opt)
    cuts=defaultdict(list)
    for (j,_),i in chosen.items():cuts[j].append(i)
    middle=[];tails=[];link={}
    for j,p in enumerate(T):
        if j not in cuts:
            tails.append(p)
            continue
        c=sorted(cuts[j])
        if len(c)<2:raise ValueError('too few cuts')
        first=len(middle)
        middle.extend(p[x:y] for x,y in zip(c,c[1:]))
        if p[0][1]!=p[-1][2]:
            tails.extend([p[:c[0]],p[c[-1]:]])
        else:
            middle.append(p[c[-1]:]+p[:c[0]])
        for a,i in enumerate(c):
            v=p[i][1]
            if v in odd:
                # connect to the segment on the right, except at the last cut
                link[v]=(first+min(a,len(c)-2), a<len(c)-1)
    result=[];joins=0
    terminal=[]
    for j,p in enumerate(T):
        x,y=p[0][1],p[-1][2]
        if j not in cuts:
            terminal.append((p,[] if x==y else [x,y]))
        elif x!=y:
            c=cuts[j]
            terminal.extend([(p[:min(c)],[x]),(p[max(c):],[y])])
    if len(terminal)!=len(tails):raise ValueError('tail inventory')
    for p,ends in terminal:
        keys=[v for v in ends if v in link]
        if not keys:
            result.append(p)
            continue
        if len(keys)!=1:raise ValueError('two short ends selected')
        v=keys[0]
        idx,left=link[v]
        if left:
            middle[idx]=(p if p[-1][2]==v else rev(p))+middle[idx]
        else:
            middle[idx]+=(p if p[0][1]==v else rev(p))
        joins+=1
    if joins!=len(link):raise ValueError('unused terminal')
    stats.update(cuts=len(chosen),odd_joins=joins,long=len(cuts),traces=len(T))
    return result+middle

def certify(edges,P):
    flat=list(chain.from_iterable(P))
    if Counter(i for i,x,y in flat)!=Counter(edges.keys()):raise ValueError('partition')
    for i,x,y in flat:
        if edges[i] not in [(x,y),(y,x)]:raise ValueError('false edge')
    for p in P:
        if not p or any(a[2]!=b[1] for a,b in zip(p,p[1:])):raise ValueError('broken chain')
    slots=[p[0][1] for p in P if p[0][1]!=p[-1][2]]
    V=set(chain.from_iterable(edges.values()))
    if len(slots)>min(len(edges),len(V)//2):raise ValueError('too many reserves')
    return slots

def plan(edges,a=None,h=None,L=None):
    """The default choice is proved for every finite input. Smaller parameters
    can be tried directly. The returned routes are always checked independently.
    """
    adj=insert_graph(edges)
    n=len(adj)
    if a is None:
        a=2
        while a**a<=n:a+=1
    if h is None:h=2*a
    if L is None:L=3*a+2
    if L<2:raise ValueError('L')
    P=[]
    while True:
        p=cycle(adj,h)
        if p is None:break
        take(adj,p)
        P.append(p)
    V=[v for v in adj if adj[v]]
    odd={x for x in V if len(adj[x])%2}
    stats=dict(a=a,n=n,h=h,L=L,cycles=len(P),vertices=len(V),odd=len(odd))
    T=traces(adj)
    P.extend(splice(T,V,odd,L,stats))
    r=certify(edges,P)
    stats.update(maximum=max(map(len,P),default=0),groups=len(P),reserves=len(r))
    if stats['maximum']>max(h,7*L):raise ValueError('length bound')
    return P,stats
