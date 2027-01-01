"""Private two-choice quota collision. Standard library, Python 3.11+.
A side has one ordered pair of jobs per person. Edges have zero-based side-local IDs.
The instance uses only b,L,R. Auxiliary structure is rebuilt from the formula.
"""
from itertools import combinations
from collections import deque
import json, argparse
from pathlib import Path

SIDES = ('L','R')

def check(x, msg='invalid'):
    if not x:
        raise ValueError(msg)

def load(p):
    return json.loads(Path(p).read_text('utf8'))

def save(p, x):
    Path(p).write_text(json.dumps(x, ensure_ascii=False, separators=(',',':'))+'\n','utf8')

def layout(formula):
    check(isinstance(formula,list) and all(isinstance(c,list) and len(c)==3 and
          all(type(x) is int and x!=0 for x in c) for c in formula),'use a list of signed triples')
    ids=sorted({abs(x) for c in formula for x in c})
    name={v:i for i,v in enumerate(ids)}
    bans=[((i,2),(i,2)) for i in range(len(ids))]
    for i,c in enumerate(formula,len(ids)):
        for k in range(3):
            for j in range(k+1):
                # j=k must be true. Every position earlier than k must be false.
                bad=(c[j]>0) ^ (j==k)
                bans.append(((i,k),(name[abs(c[j])],int(bad))))
    if not ids:
        # The empty conjunction has one assignment. Use a forced row.
        bans=[((0,1),(0,1)),((0,2),(0,2))]
    return ids, max(1,len(ids)+len(formula)), bans

def seed():
    """32 vertices. On each side use two K4 minus an edge and a 12-rung ladder."""
    def rails(o, order):
        d=16-o
        cap1=[o+i for i in range(4)]
        cap2=[o+12+i for i in range(4)]
        edges=[]
        for cap in (cap1,cap2):
            edges.extend(list(combinations(cap,2))[1:])
        rows=[]
        for i in order:
            rows.extend([(d+i,d+4+i),(d+8+i,d+12+i)])
        rows.extend((o+4+i,o+8+i) for i in range(4))
        edges.extend(rows)
        chain=[cap1[:2],*rows,cap2[:2]]
        for u,v in zip(chain,chain[1:]):
            edges.extend(zip(u,v))
        return edges
    return {'L':rails(0,[0,1,2,3]), 'R':rails(16,[2,3,0,1])}

def simple_cubic(raw, n):
    fill=seed()
    out={s:[] for s in SIDES}
    seen=set()
    for s in SIDES:
        for a,b in raw[s]:
            key=tuple(sorted((a,b)))
            if key not in seen:
                seen.add(key)
                out[s].append((a,b))
                continue
            for h in SIDES:
                local=fill[h]
                if h==s:
                    u,v=local[0]
                    out[h].extend([(a,n+u),(n+v,b)])
                    local=local[1:]
                out[h].extend((u+n,v+n) for u,v in local)
            n+=32
    return out,n

def simple_general(raw,n,q):
    """For q>3 use K_(2q+1) minus one edge, in the side being modified."""
    out={s:[] for s in SIDES}
    seen=set()
    for s in SIDES:
        for a,b in raw[s]:
            key=tuple(sorted((a,b)))
            if key in seen:
                out[s].extend([(a,n),(n+1,b)])
                out[s].extend(e for e in combinations(range(n,n+2*q+1),2) if e!=(n,n+1))
                n+=2*q+1
            else:
                seen.add(key)
                out[s].append((a,b))
    return out,n

def pack(raw, n, q):
    G={'b':[q]*n}
    for s in SIDES:
        es=raw[s]
        G[s]={'people':len(es),'jobs':[v for pair in es for v in pair],
              'edges':[[k//2,k] for k in range(2*len(es))]}
    return G

def unpack(G, simple=False):
    """Validate the original private-job format, allowing arbitrary job/edge order."""
    n=len(G['b'])
    check(all(type(x) is int and x>=0 for x in G['b']),'quotas')
    seen=set()
    pairs={}
    deg={}
    for s in SIDES:
        p=G[s]['people']
        jobs,edges=G[s]['jobs'],G[s]['edges']
        check(type(p) is int and p>=0 and len(jobs)==len(edges)==2*p,'size')
        check(all(type(x) is int and 0<=x<n for x in jobs),'job classes')
        check(sorted(v for _,v in edges)==list(range(2*p)),'jobs not private')
        people=[[] for _ in range(p)]
        for k,(u,v) in enumerate(edges):
            check(type(u) is type(v) is int and 0<=u<p,'person')
            people[u].append((k,jobs[v]))
        deg[s]=[0]*n
        pairs[s]=[]
        for line in people:
            check(len(line)==2 and line[0][1]!=line[1][1],'two distinct classes')
            (j,a),(k,b)=line
            key=tuple(sorted((a,b)))
            check(not simple or key not in seen,'parallel edges')
            seen.add(key)
            deg[s][a]+=1;deg[s][b]+=1
            pairs[s].append((a,b,j,k))
    return pairs,deg

def compile_sat(formula,q=3,simple=False):
    check(type(q) is int and q>=3,'q>=3')
    ids,N,bans=layout(formula)
    paths={(i,l):[] for i in range(N) for l in range(3)}
    raw={'L':[],'R':[]}
    def bundle(s,u,v,r):
        raw[s].extend([(u,v)]*r)
    n=0
    def segment():
        nonlocal n
        n+=2
        return n-2,n-1
    def couple(k,l,guard):
        p=segment()
        z=segment()
        paths[k].append(p);paths[l].append(z)
        u,v=p
        w,h=z[::-1] if guard else z
        bundle('L',u,v,q-1);bundle('L',w,h,q-1)
        bundle('L',u,w,1);bundle('L',v,h,1)
    for i in range(N):
        for k,l in combinations(range(3),2):
            couple((i,k),(i,l),True)
    for k,l in bans:
        couple(k,l,False)
    links=[segment() for _ in range(N)]
    for u,v in links:
        bundle('L',u,v,q)
    widths=[]
    for i in range(N):
        width=max(len(paths[i,k]) for k in range(3))
        widths.append(width)
        for k in range(3):
            cells=paths[i,k]
            while len(cells)<width:
                cells.append(segment())
                bundle('L',*cells[-1],q)
            for e,f in zip(cells,cells[1:]):
                bundle('R',e[1],f[0],q)
        for end in (0,1):
            hub=[links[(i+end)%N][1-end]]+[paths[i,k][-end][end] for k in range(3)]
            a,b,c=1,q//2,(q-1)//2
            for (u,v),r in zip(combinations(hub,2),(a,b,c,c,b,a)):
                bundle('R',u,v,r)
    base=n
    if simple:
        raw,n=simple_cubic(raw,n) if q==3 else simple_general(raw,n,q)
    G=pack(raw,n,q)
    _,deg=unpack(G,simple)
    check(all(a+b==2*q for a,b in zip(deg['L'],deg['R'])),'total regularity')
    if simple and q>3:
        check(deg['L'][:base]==deg['R'][:base]==[q]*base,'original degrees')
        check(all(x in (0,2*q) for x in deg['L'][base:]),'dummy degree')
    else:
        check(deg['L']==deg['R']==G['b'],'side regularity')
    return G,dict(paths=paths,links=links,widths=widths,base=base,ids=ids)

def selection(formula,ids,true):
    check(set(true)<=set(ids),'unknown variable')
    val={i:int(i in true) for i in ids}
    lane=list(val.values())
    for c in formula:
        hit=[k for k,x in enumerate(c) if val[abs(x)]==(x>0)]
        check(hit,'assignment does not satisfy')
        lane.append(hit[0])
    return lane or [0]

def target(G,meta,lane):
    d=[0]*len(G['b'])
    q=G['b'][0]
    check(len(lane)==len(meta['links']))
    for i,k in enumerate(lane):
        for u,v in [meta['links'][i],*meta['paths'][i,k]]:
            d[u],d[v]=q,-q
    return d

def route(edges,d):
    """Undirected unit-capacity flow. A positive edge value points from a to b."""
    n=len(d)
    adj=[[] for _ in d]
    f=[0]*len(edges)
    for j,(a,b,_,_) in enumerate(edges):
        adj[a].append((b,j,1));adj[b].append((a,j,-1))
    left=d[:]
    check(sum(left)==0,'imbalanced')
    for root in range(n):
        while left[root]<0:
            prev={root:None}
            queue=deque([root])
            dest=None
            while queue and dest is None:
                u=queue.popleft()
                for v,j,sign in adj[u]:
                    if v in prev or f[j]==sign:
                        continue
                    prev[v]=(u,j,sign)
                    if left[v]>0:
                        dest=v
                        break
                    queue.append(v)
            if dest is None:
                return None
            left[root]+=1
            left[dest]-=1
            while dest!=root:
                u,j,sign=prev[dest]
                f[j]+=sign;dest=u
    check(not any(left))
    return f

def realize(G,d):
    """Return both original matchings, or None if this exact difference is impossible.
    Requires 2*b = degree. d=0 gives an ordinary solution twice.
    """
    pairs,deg=unpack(G)
    n=len(G['b'])
    check(len(d)==n and all(type(x) is int for x in d),'integral difference')
    check(all(deg['L'][v]+deg['R'][v]==2*G['b'][v] for v in range(n)),'noncentral quotas')
    sol=[{s:[None]*len(pairs[s]) for s in SIDES} for _ in range(2)]
    rem=[]
    adj=[[] for _ in range(n)]
    for s in SIDES:
        f=route(pairs[s], d if s=='L' else [-z for z in d])
        if f is None:
            return None
        for u,((a,b,j,k),x) in enumerate(zip(pairs[s],f)):
            if x:
                sol[0][s][u],sol[1][s][u]=(k,j) if x==1 else (j,k)
            else:
                t=len(rem)
                rem.append((s,u))
                adj[a].append((t,b,k));adj[b].append((t,a,j))
    check(all(len(a)%2==0 for a in adj),'residual parity')
    done=set()
    for root in range(n):
        v=root
        while adj[v]:
            t,w,k=adj[v].pop()
            if t in done:
                continue
            done.add(t)
            s,u=rem[t]
            sol[0][s][u]=sol[1][s][u]=k
            v=w
        check(v==root,'open walk')
    check(len(done)==len(rem))
    for z in sol:
        z['u']=check_one(G,z)
    check([x-y for x,y in zip(sol[0]['u'],sol[1]['u'])]==d,'lift mismatch')
    return sol

def check_one(G,sol):
    counts={}
    for s in SIDES:
        used=set()
        c=counts[s]=[0]*len(G['b'])
        check(len(sol[s])==G[s]['people'],'incomplete')
        for i,k in enumerate(sol[s]):
            check(type(k) is int and 0<=k<len(G[s]['edges']),'edge ID')
            u,v=G[s]['edges'][k]
            check(u==i and v not in used,'identity/capacity')
            used.add(v)
            c[G[s]['jobs'][v]]+=1
    check([x+y for x,y in zip(counts['L'],counts['R'])]==G['b'],'joint quotas')
    check(sol.get('u',counts['L'])==counts['L'],'left counts')
    return counts['L']

def check_pair(G,pair,q):
    check(len(pair)==2 and q>=2)
    a,b=(check_one(G,x) for x in pair)
    d=[x-y for x,y in zip(a,b)]
    check(any(d) and all(x%q==0 for x in d),'no collision')
    return d

def decode(formula,G,meta,pair):
    q=G['b'][0]
    d=check_pair(G,pair,q)
    lane=[]
    for i,(a,b) in enumerate(meta['links']):
        active=[k for k in range(3) if d[meta['paths'][i,k][0][0]]]
        check(len(active)==1 and abs(d[a])==q and d[b]==-d[a],'bad stage')
        lane.append(active[0])
    ids=meta['ids']
    true=[v for v,k in zip(ids,lane) if k==1]
    check(lane==selection(formula,ids,true),'wrong assignment or non-first literal')
    rep=target(G,meta,lane)
    check(d==rep or d==[-x for x in rep],'unexpected difference')
    return true

def witness(formula,G,meta,true):
    lane=selection(formula,meta['ids'],true)
    pair=realize(G,target(G,meta,lane))
    check(pair is not None and decode(formula,G,meta,pair)==sorted(set(true)))
    return pair

def main():
    ap=argparse.ArgumentParser()
    ap.add_argument('cnf')
    ap.add_argument('--q',type=int,default=3)
    ap.add_argument('--simple',action='store_true')
    ap.add_argument('--graph')
    group=ap.add_mutually_exclusive_group()
    group.add_argument('--true',type=int,nargs='*')
    group.add_argument('--decode')
    ap.add_argument('--pair')
    a=ap.parse_args()
    f=load(a.cnf)
    G,m=compile_sat(f,a.q,a.simple)
    if a.graph: save(a.graph,G)
    info={'classes':len(G['b']),'people':{s:G[s]['people'] for s in SIDES},
          'support_if_yes':2*sum(x+1 for x in m['widths'])}
    if a.true is not None:
        pair=witness(f,G,m,a.true)
        if a.pair: save(a.pair,pair)
        else: info['pair']=pair
    elif a.decode:
        info['true']=decode(f,G,m,load(a.decode))
    print(json.dumps(info,ensure_ascii=False))

if __name__=='__main__':
    main()
