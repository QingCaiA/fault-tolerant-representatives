"""Find a shortest deployable support. Python 3.10+, standard library."""
import json,sys
from collections import Counter,defaultdict,deque
from itertools import product,combinations
from functools import cache
from pathlib import Path
from tree import Problem,Node
from reader import Seed

def parts(n,bound,p=()):
    if n==len(p):
        yield p
        return
    for i in range(min(bound,2+max(p,default=-1))):yield from parts(n,bound,p+(i,))

def members(a):
    while a:
        i=(a&-a).bit_length()-1
        yield i
        a^=1<<i

def first(x):return (x&-x).bit_length()-1

def addresses(P,S,B):
    tail=["*"]*(P.d["n"]-3-P.k)
    for i in S:
        for j,pin in enumerate(P.pins):
            if pin:
                a=pin[1][P.raw[i][0][0][j]]
                if a!="*":tail[pin[0]-3-P.k]=a
    return [format(i,"03b")+"0"*P.k+"".join(tail)
            for i in range(8) if not B>>i&1]

def stations(P,t,S):
    # Enumerate colour extensions in anchor-first order. Only base values are expanded.
    allvals=[x[t+1] for x,q,c in P.raw]
    vals=list(dict.fromkeys([allvals[i] for i in S]+allvals))
    typ=P.root.types[t]
    limit=P.d["budget"][t]
    for colors in parts(len(vals),limit):
        f=dict(zip(vals,colors))
        u=Counter((typ[x],f[x]) for x in vals)
        if max(u.values())<=P.d["budget"][2]:
            yield tuple(f[x] for x in allvals),u

def archives(P,S):
    L,R,K,fast,slow=P.d["budget"]
    @cache
    def separate(G,s):
        if len(G)==1:return G[0]
        if not s or len(G)>(1<<min(s,len(G))):return None
        for j,x in enumerate(P.names):
            a=tuple(i for i in G if x not in P.images[P.img[i]])
            if a and len(a)<len(G):
                b=tuple(i for i in G if i not in a)
                l=separate(a,s-1);r=separate(b,s-1)
                if l is not None and r is not None:return [j,l,r]
        return None
    @cache
    def priv(G):
        choices=[]
        for z in parts(len(G),K):
            groups={}
            for c in sorted(set(z)):
                U=tuple(i for i,a in zip(G,z) if a==c)
                if len({P.img[i] for i in U})!=len(U):break
                tree=separate(U,min(slow,len(U)-1))
                if tree is None:break
                groups[c]=tree
            else:choices.append((z,groups))
        return choices
    unique=set()
    for (l,u),(r,v) in product(stations(P,0,S),stations(P,1,S)):
        counts=defaultdict(Counter)
        for (i,a),(j,b) in product(u,v):
            for w,n in P.N.get((i,j),{}).items():counts[a,b][w]+=u[i,a]*v[j,b]*n
        if any(max(C.values())>K for C in counts.values()):continue
        base=list(zip(l,r))
        blocks={p:tuple(i for i,q in enumerate(base) if q==p) for p in sorted(set(base))}
        if counts!={p:Counter(P.img[i] for i in G) for p,G in blocks.items()}:
            raise ArithmeticError("convolution")
        for choices in product(*(priv(G) for G in blocks.values())):
            z=[0]*len(base);slowtrees={}
            for (p,G),(zz,gg) in zip(blocks.items(),choices):
                for i,c in zip(G,zz):z[i]=c
                for c,t in gg.items():slowtrees[p+(c,)]=t
            keys=tuple(zip(l,r,z))
            sig=frozenset(frozenset(i for i in S if keys[i]==k) for k in {keys[i] for i in S})
            if sig in unique:continue
            unique.add(sig)
            yield keys,slowtrees

def graph(P,S):
    depth=P.d["budget"][3];W=P.images
    bans=[sum(1<<i for i,w in enumerate(W) if x in w) for x in P.names]
    after=[sum(1<<i for i,w in enumerate(W) if not set(w).intersection(y)) for y in W]
    sources={w:[i for i in S if P.img[i]==w] for w in sorted({P.img[i] for i in S})}
    V=[sum(1<<w for w in T) for k in range(1,len(sources)+1) for T in combinations(sources,k)
       if not any(all(b>>w&1 for w in T) for b in bans)]
    G={i:{} for i in V}
    @cache
    def answer(U,Y,d):
        direct=Y
        for i in members(U):direct&=after[i]
        if direct:return first(direct)
        if d:
            for j,b in enumerate(bans):
                if U&b and U&~b:
                    l=answer(U&~b,Y,d-1)
                    if l is None:continue
                    r=answer(U&b,Y,d-1)
                    if r is not None:return [j,l,r]
        return None
    @cache
    def reply(U,J):
        trees=[]
        for b in [0]+bans:
            t=answer(U,J&~b,min(depth,U.bit_count()-1))
            if t is None:return None
            trees.append(t)
        return trees
    for keys,slow in archives(P,S):
        for a in product(*sources.values()):
            rep=dict(zip(sources,a))
            for I in V:
                blocks=Counter()
                for w in members(I):blocks[keys[rep[w]]]+=1<<w
                for J in V:
                    if J in G[I]:continue
                    if all(reply(U,J) is not None for U in blocks.values()):
                        G[I][J]=(keys,slow,rep,blocks)
    def witness(I,J):
        keys,slow,rep,blocks=G[I][J]
        return dict(src=I,dst=J,rep=[[w,rep[w]] for w in members(I)],
                    keys=keys,slow=[[k,t] for k,t in sorted(slow.items())],
                    fast=[[k,reply(U,J)] for k,U in sorted(blocks.items())])
    return G,witness,bans

def shortest(G):
    best=None
    for start in G:
        seen={start};q=deque([(start,0)])
        while q:
            v,k=q.popleft()
            if best and k+1>=best:break
            if start in G[v]:best=k+1;break
            for u in G[v]:
                if u not in seen:seen.add(u);q.append((u,k+1))
    return best

def horizon(G):
    r={}
    while len(r)<len(G):
        more={i:1+max((r[j] for j in G[i]),default=0) for i in G if i not in r and G[i].keys()<=r.keys()}
        if not more:return None
        r.update(more)
    return max(r.values(),default=0)

def walk(G,p,witness):
    # P[k][i][j] stores the midpoint of a feasible walk of length k.
    if not p:return None
    lengths={p};todo=[p]
    while todo:
        k=todo.pop()
        if k>1:
            for j in (k//2,k-k//2):
                if j not in lengths:todo.append(j);lengths.add(j)
    M={1:{i:dict.fromkeys(G[i]) for i in G}}
    for k in sorted(lengths-{1}):
        u=k//2;A=M[u];B=M[k-u]
        out={i:{} for i in G}
        for i in G:
            for a in A[i]:
                for j in B[a]:out[i].setdefault(j,a)
        M[k]=out
    root=next((i for i,R in M[p].items() if i in R),None)
    if root is None:return None
    seq=[];indices={};stack=[(root,root,p)]
    while stack:
        u=stack[-1];i,j,k=u
        if u in indices:stack.pop();continue
        if k==1:item=witness(i,j)
        else:
            a=M[k][i][j];v=(i,a,k//2);w=(a,j,k-k//2)
            if v not in indices:stack.append(v);continue
            if w not in indices:stack.append(w);continue
            item=[indices[v],indices[w]]
        stack.pop();indices[u]=len(seq);seq.append(item)
    return root,seq

def solve(d):
    Node.batch.cache_clear()
    P=Problem(d);detail=[]
    for S,weights,win,B in P.tables():
        G,witness,bans=graph(P,S)
        m=shortest(G);p=d["period"] or m
        path=walk(G,p,witness)
        detail.append([S,len(G),sum(map(len,G.values())),m,None if m else horizon(G)])
        if path:
            root,seq=path
            addr=addresses(P,S,B);seed=Seed(d["n"],addr)
            return dict(ok=True,support=S,weights=list(map(str,weights)),winners=win,
                        originals=[list(w[0]) for w,q,c in P.raw],patterns=addr,centre=seed.p,
                        open=[first(root&~b) for b in [0]+bans],sequence=seq,period=p),P.stats,detail
    return dict(ok=False),P.stats,detail

if __name__=="__main__":
    from budget import describe
    d=json.loads(Path(sys.argv[1]).read_text(encoding="utf8"))
    ans,stats,detail=solve(d)
    Path(sys.argv[2]).write_text(json.dumps(ans,separators=(",",":"))+"\n",encoding="utf8")
    print(json.dumps(dict(ok=ans["ok"],communication=describe(d),stats=stats,graphs=detail)))
