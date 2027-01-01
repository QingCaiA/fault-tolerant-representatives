"""Polynomial subproblems at degree 2q. Only the Python standard library."""
from collections import deque
from itertools import combinations
from tight import check, SIDES, unpack, route, realize, check_pair, load
import json,argparse

def parts(n,es):
    adj=[[] for _ in range(n)]
    for j,(a,b,_,_) in enumerate(es):
        adj[a].append((b,j));adj[b].append((a,j))
    seen=set()
    for v in range(n):
        if v in seen: continue
        vs=[v];seen.add(v)
        idx=[]
        for u in vs:
            for w,j in adj[u]:
                if u<w:idx.append(j)
                if w not in seen:
                    vs.append(w);seen.add(w)
        name={u:i for i,u in enumerate(vs)}
        yield vs,[(name[es[j][0]],name[es[j][1]],-1,-1) for j in idx]

def pairable(es,n,a,b,q):
    d=[0]*n
    d[a],d[b]=q,-q
    return route(es,d) is not None

def basic(G,q):
    pairs,deg=unpack(G)
    n=len(G['b'])
    check(type(q) is int and q>=2 and G['b']==[q]*n,'uniform quotas')
    check(all(deg['L'][i]+deg['R'][i]<=2*q for i in range(n)),'degree > 2q')
    if sum(map(len,pairs.values()))!=n*q:
        return pairs,None
    return pairs,{i for i in range(n) if deg['L'][i]==q}

def yes(G,d,q):
    p=realize(G,d)
    check(p is not None and check_pair(G,p,q)==d,'recovery')
    return {'status':'yes','difference':d,'pair':p}

def support(G,q,S):
    """Decide if there is a collision changing exactly S (components of order <=4)."""
    S=set(S)
    es,E=basic(G,q)
    n=len(G['b'])
    if not S or E is None or not S<=E:
        return {'status':'no','reason':'ineligible'}
    adj={v:[] for v in S}
    def edge(a,b):
        adj[a].append(b);adj[b].append(a)
    for s in SIDES:
        for vs,lines in parts(n,es[s]):
            if len(vs)>4:
                return {'status':'outside_domain'}
            active=[k for k,i in enumerate(vs) if i in S]
            if len(active)%2:
                return {'status':'no','reason':'odd','side':s,'part':vs}
            if len(active)==2:
                a,b=active
                if not pairable(lines,len(vs),a,b,q):
                    return {'status':'no','reason':'cut','side':s,'part':vs}
                edge(vs[a],vs[b])
            if len(active)==4:
                for a,b,_,_ in lines:
                    edge(vs[a],vs[b])
    d=[0]*n
    for start in sorted(S):
        if d[start]: continue
        seen=[start];d[start]=q
        for v in seen:
            for u in adj[v]:
                if d[u]==d[v]:
                    return {'status':'no','reason':'not_bipartite','edge':[u,v]}
                if not d[u]:
                    d[u]=-d[v];seen.append(u)
    return yes(G,d,q)

def find_cycle(nodes,edges):
    """Iterative, edge-indexed search, retaining parallel edges."""
    adj=[[] for _ in range(nodes)]
    for k,(a,b) in edges.items():
        adj[a].append((b,k));adj[b].append((a,k))
    parent={}
    done=set()
    for start in range(nodes):
        if start in parent: continue
        parent[start]=(None,None)
        walk=[start]
        while walk:
            a=walk[-1]
            if not adj[a]:
                done.add(walk.pop());continue
            b,k=adj[a].pop()
            if k==parent[a][1] or b in done: continue
            if b not in parent:
                parent[b]=(a,k)
                walk.append(b)
            else:
                cycle=[k]
                while a!=b:
                    a,k=parent[a]
                    cycle.append(k)
                return cycle
    return None

def decide(G,q):
    """Guaranteed for <=3 eligible vertices per original component on each side.
    More generally, the found cycle may use at most one block of each component.
    An unsupported cycle reports outside_domain, never a false no.
    """
    es,E=basic(G,q)
    if E is None:
        return {'status':'no','reason':'total'}
    n=len(G['b'])
    blocks=[]
    owner=[]
    ends={i:[] for i in sorted(E)}
    for s in SIDES:
        for j,(vs,lines) in enumerate(parts(n,es[s])):
            groups=[]
            for k,v in enumerate(vs):
                if v not in E: continue
                for r,block in groups:
                    if pairable(lines,len(vs),r,k,q):
                        break
                else:
                    block=len(blocks)
                    groups.append((k,block))
                    blocks.append([])
                    owner.append((s,j))
                ends[v].append(block)
                blocks[block].append(v)
    z=find_cycle(len(blocks),ends)
    base={'blocks':blocks,'owner':owner,'class_edges':ends}
    if z is None: return dict(status='no',reason='forest',**base)
    used={b for k in z for b in ends[k]}
    if len({owner[b] for b in used})!=len(used):
        return dict(status='outside_domain',cycle=z,**base)
    d=[0]*n
    for i,k in enumerate(z): d[k]=q*(-1)**i
    return dict(cycle=z,**yes(G,d,q))

if __name__=='__main__':
    ap=argparse.ArgumentParser()
    ap.add_argument('graph')
    ap.add_argument('--q',type=int,default=3)
    ap.add_argument('--support',type=int,nargs='*')
    a=ap.parse_args()
    G=load(a.graph)
    result=decide(G,a.q) if a.support is None else support(G,a.q,a.support)
    print(json.dumps(result,ensure_ascii=False))
