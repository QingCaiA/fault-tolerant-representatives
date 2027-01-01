"""Unweighted Edmonds alternating forest with blossom contraction.
One exposed root per search. Labels in the output are the input labels.
"""

def maximum(V,edges):
    names=sorted(V)
    ix={x:i for i,x in enumerate(names)}
    n=len(names)
    adj=[set() for _ in names]
    for a,b in edges:
        if a==b: raise ValueError('loop')
        if a in ix and b in ix:
            x,y=ix[a],ix[b]
            adj[x].add(y);adj[y].add(x)
    adj=[sorted(nbrs) for nbrs in adj]
    mate=[-1]*n
    def augment(root):
        base=list(range(n))
        parent=[-1]*n
        queue=[root]
        even={root}
        def stem(x):
            while True:
                x=base[x]
                yield x
                if mate[x]<0:break
                x=parent[mate[x]]
                if x<0:raise RuntimeError('stem')
        def fold(v,other,join,contract):
            while base[v]!=join:
                contract.update((base[v],base[mate[v]]))
                parent[v]=other
                other=mate[v]
                v=parent[other]
        for v in queue:
            for u in adj[v]:
                if base[v]==base[u] or mate[v]==u:continue
                if u in even:
                    anc=set(stem(v))
                    join=next(i for i in stem(u) if i in anc)
                    contract=set()
                    fold(v,u,join,contract)
                    fold(u,v,join,contract)
                    for x in range(n):
                        if base[x] in contract:
                            base[x]=join
                            if x not in even:
                                queue.append(x);even.add(x)
                elif parent[u]<0:
                    parent[u]=v
                    w=mate[u]
                    if w<0:
                        while u>=0:
                            v=parent[u]
                            z=mate[v]
                            mate[u]=v;mate[v]=u
                            u=z
                        return True
                    if w not in even:
                        even.add(w);queue.append(w)
        return False
    for x in range(n):
        if mate[x]<0:augment(x)
    if not all(j<0 or (j in adj[i] and mate[j]==i) for i,j in enumerate(mate)):
        raise RuntimeError('invalid witness')
    return [(names[i],names[j]) for i,j in enumerate(mate) if j>i]

