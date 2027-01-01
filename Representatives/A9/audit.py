"""Independent finite checks. No solver, online data, or private project dependency."""
from itertools import product, combinations_with_replacement
from functools import lru_cache
from collections import Counter,deque
from pathlib import Path
import sys,random
from tight import (compile_sat, seed, pack, SIDES, realize,
                   check, save, witness, decode, check_pair)

def read_graph(G,q,simple=False):
    raw={}
    n=len(G['b'])
    assert set(G)=={'b','L','R'} and G['b']==[q]*n
    both=[]
    for s in SIDES:
        h=G[s]
        p=h['people']
        assert len(h['edges'])==len(h['jobs'])==2*p
        assert sorted(x[1] for x in h['edges'])==list(range(2*p))
        people=[[] for _ in range(p)]
        for u,v in h['edges']:
            people[u].append(h['jobs'][v])
        raw[s]=[]
        for line in people:
            a,b=line
            assert 0<=a<n and 0<=b<n and a!=b
            raw[s].append((a,b))
            both.append(tuple(sorted((a,b))))
    assert Counter(v for e in both for v in e)=={v:2*q for v in range(n)}
    if simple:
        assert len(set(both))==len(both)
    return raw

def raw_pair(G,pair,q):
    us=[]
    for sol in pair:
        cnt=[]
        for s in SIDES:
            h=G[s]
            assert all(0<=k<len(h['edges']) for k in sol[s])
            chosen=[h['edges'][k] for k in sol[s]]
            assert [u for u,v in chosen]==list(range(h['people']))
            assert len({v for u,v in chosen})==len(chosen)
            cnt.append(Counter(h['jobs'][v] for u,v in chosen))
        assert cnt[0]+cnt[1]==dict(enumerate(G['b']))
        us.append(tuple(cnt[0][i] for i in range(len(G['b']))))
    assert len(us)==2 and us[0]!=us[1]
    d=tuple(a-b for a,b in zip(*us))
    assert all(x%q==0 for x in d)
    return d

def brute(G,q):
    """All literal private job choices, no pruning."""
    raw=read_graph(G,q)
    edges=raw['L']+raw['R']
    n=len(G['b'])
    rows=Counter()
    for x in product((0,1),repeat=len(edges)):
        c=[0]*n
        for e,k in zip(edges,x):
            c[e[k]]+=1
        if c==G['b']:
            u=[0]*n
            for e,k in zip(raw['L'],x):
                u[e[k]]+=1
            rows[tuple(u)]+=1
    D={tuple(x-y for x,y in zip(u,v)) for u in rows for v in rows
       if all((x-y)%q==0 for x,y in zip(u,v))}
    return D,rows

@lru_cache(None)
def local(n,edges,q):
    """All local boundaries via signed choices for the actual people."""
    states={(0,)*n}
    for a,b in edges:
        ns=set(states)
        for u in states:
            for v,w in [(a,b),(b,a)]:
                z=list(u)
                z[v]+=1;z[w]-=1
                ns.add(tuple(z))
        states=ns
    return sorted(z for z in states if all(x%q==0 and abs(x)<=q for x in z))

def raw_differences(G,q):
    """Does not read lane labels or the source formula. Join two tables per vertex."""
    raw=read_graph(G,q)
    n=len(G['b'])
    fac=[]
    touched=[[] for _ in range(n)]
    for s in SIDES:
        adj=[[] for _ in range(n)]
        for a,b in raw[s]:
            adj[a].append(b);adj[b].append(a)
        todo=set(range(n))
        while todo:
            root=todo.pop()
            cc=[root]
            for a in cc:
                for b in adj[a]:
                    if b in todo:
                        cc.append(b)
                        todo.remove(b)
            assert len(cc)<=4
            cc.sort()
            es=tuple(sorted((i,cc.index(b)) for i,a in enumerate(cc) for b in adj[a] if a<b))
            for a in cc:
                touched[a].append(len(fac))
            # Reversing all signs preserves each table, including the right side.
            fac.append((cc,local(len(cc),es,q)))
    assert all(len(f)==2 for f in touched)
    board=[{-q,0,q} for _ in range(n)]
    def search(dom,queue):
        while queue:
            f=queue.popleft()
            cc,tab=fac[f]
            valid=[z for z in tab if all(x in dom[a] for a,x in zip(cc,z))]
            if not valid:
                return
            for a,t in zip(cc,zip(*valid)):
                r=set(t)
                if r!=dom[a]:
                    dom[a]=r
                    for g in touched[a]:
                        if g!=f: queue.append(g)
        pick=min((a for a in range(n) if len(dom[a])>1),key=lambda a:len(dom[a]),default=None)
        if pick is None:
            yield tuple(next(iter(x)) for x in dom)
        else:
            for x in sorted(dom[pick]):
                child=dom[:]
                child[pick]={x}
                yield from search(child,deque(touched[pick]))
    return set(search(board,deque(range(len(fac)))))

def truth(f):
    vs=sorted({abs(x) for c in f for x in c})
    for bits in product([False,True],repeat=len(vs)):
        t={i for i,b in zip(vs,bits) if b}
        if all(any((abs(x) in t)==(x>0) for x in c) for c in f):
            yield sorted(t)

def projection(d):
    k=next(x for x in d if x)
    return d if k>0 else tuple(-x for x in d)

def audit_sat(f,q,tot):
    G,m=compile_sat(f,q)
    raw=read_graph(G,q)
    n=len(G['b'])
    assert all(Counter(v for edge in raw[s] for v in edge)=={v:q for v in range(n)} for s in SIDES)
    ordinary=realize(G,[0]*n)
    assert ordinary and ordinary[0]==ordinary[1]
    D=raw_differences(G,q)
    assert (0,)*n in D
    D.remove((0,)*n)
    A=list(truth(f))
    seen=set();supp=set()
    for true in A:
        pair=witness(f,G,m,true)
        d=raw_pair(G,pair,q)
        assert decode(f,G,m,pair[::-1])==true
        seen.add(projection(d))
        supp.add(tuple(i for i,x in enumerate(d) if x))
    assert len(A)==len(supp)==len(seen)
    assert all(len(s)==2*sum(1+w for w in m['widths']) for s in supp)
    assert D==seen|{tuple(-x for x in d) for d in seen}
    for d in sorted(D):
        pair=realize(G,list(d))
        assert raw_pair(G,pair,q)==d and decode(f,G,m,pair) in A
    tot.update(cases=1,satisfiable=int(bool(A)),assignments=len(A),
               signed_nonzero=len(D),classes=n,people=sum(len(raw[s]) for s in SIDES))
    return D,A

def adjacent_seed():
    raw=seed()
    G=pack(raw,32,3)
    read_graph(G,3,True)
    # Explicitly check the cuts behind the rigidity proof, as well as connectivity
    # after removing the port edge. One use of a single edge imposes equality.
    cuts={}
    for s,base in [('L',0),('R',16)]:
        edges=raw[s]
        assert Counter(v for e in edges for v in e)=={i:3 for i in range(32)}
        reach={edges[0][0]}
        for _ in range(32):
            for u,v in edges[1:]:
                if u in reach or v in reach:
                    reach.update((u,v))
        assert len(reach)==32
        rows=edges[10:22]
        assert len(rows)==12
        S=set(range(base,base+4))
        cuts[s]=[]
        for row in rows+[None]:
            m=sum((a in S)!=(b in S) for a,b in edges)
            assert m==2
            cuts[s].append(m)
            if row:
                assert S.isdisjoint(row)
                S.update(row)
        assert S==set(range(32))-set(range(base+12,base+16))
    tuples=[]
    for o,s,h in [(0,'L','R'),(16,'R','L')]:
        for i in range(4):
            p,u,v,w=[o+i+4*k for k in range(4)]
            assert (p,u) in raw[h][10:22] and (v,w) in raw[h][10:22]
            assert (u,v) in raw[s][10:22] and (p,v) in raw[h]
            tuples.append((p,u,v,w))
    assert sorted(sum((list(t) for t in tuples),[]))==list(range(32))
    possible=[z for z in product((-1,0,1),repeat=4)
              if all(x+y==0 for x,y in zip(z,z[1:])) and abs(z[0]+z[2])<=1]
    assert possible==[(0,)*4]
    return dict(edges=raw,cuts=cuts,tuples=tuples,possible=possible)

def examples(out):
    f=[[1,-2,3],[2,-1,3]]
    save(out/'demo-cnf.json',f)
    sizes={}
    for tag,q,simple in [('demo',3,False),('simple',3,True),('even',4,False)]:
        G,m=compile_sat(f,q,simple)
        raw=read_graph(G,q,simple)
        assert all(Counter(v for edge in raw[s] for v in edge)==dict(enumerate(G['b'])) for s in SIDES)
        pair=witness(f,G,m,[3])
        d=raw_pair(G,pair,q)
        assert decode(f,G,m,pair)==[3]
        save(out/(tag+'.json'),G);save(out/(tag+'-pair.json'),pair)
        sizes[tag]=dict(q=q,n=len(d),people=len(raw['L'])+len(raw['R']),support=sum(x!=0 for x in d))
    f=[[1,1,1],[-1,-1,-1]]
    G,m=compile_sat(f,3)
    save(out/'no-cnf.json',f);save(out/'no.json',G)
    D=raw_differences(G,3)
    assert D=={(0,)*len(G['b'])}
    save(out/'no-ordinary.json',realize(G,[0]*len(G['b']))[0])
    sizes['no']=dict(n=len(G['b']),differences=len(D))
    return sizes

def run(out):
    if not __debug__: raise RuntimeError('Assertions must be enabled')
    out.mkdir(exist_ok=True,parents=True)
    save(out/'seed.json',adjacent_seed())
    raw={'L':[(0,1)]*2+[(2,3)]*2+[(0,2),(1,3)],'R':[(0,3)]*3+[(1,2)]*3}
    G=pack(raw,4,3)
    D,rows=brute(G,3)
    assert D==raw_differences(G,3)=={(0,)*4}
    save(out/'four.json',G)
    save(out/'four-table.json',[dict(u=u,count=rows[u]) for u in sorted(rows)])
    totals=dict(four=dict(matches=sum(rows.values()),usages=len(rows)),examples=examples(out))
    print('seed, ordinary and examples OK',flush=True)
    rng=random.Random(20270101)
    bits=Counter()
    for i in range(160):
        edges=[]
        for _ in range(6):
            a=[0,1,2,3]
            rng.shuffle(a)
            edges.extend([a[:2],a[2:]])
        rng.shuffle(edges)
        k=6 if i<60 else rng.randrange(13)
        if i<60:
            # Three perfect matchings per side.
            edges=[]
            for _ in range(6):
                a=[0,1,2,3]
                rng.shuffle(a)
                edges.extend([a[:2],a[2:]])
        G=pack({'L':edges[:k],'R':edges[k:]},4,3)
        D,rows=brute(G,3)
        assert D==raw_differences(G,3)
        for d in product((-3,0,3),repeat=4):
            if sum(d): continue
            p=realize(G,list(d))
            assert (p is not None)==(d in D)
            if any(d) and p: assert raw_pair(G,p,3)==d
            bits.update(queries=1,realized=int(p is not None))
        bits.update(graphs=1,yes=int(len(D)>1),matches=sum(rows.values()),usages=len(rows))
    totals['brute4']=dict(bits)
    print('direct choices',bits,flush=True)
    tests=Counter()
    cnfs=[list(x) for x in combinations_with_replacement([-2,-1,1,2],3)]
    for q in (3,4,5,6,7):
        for f in [[],[[1,1,1],[-1,-1,-1]],[[1,-2,3],[2,-1,3]],[[7,7,-7],[-11,3,-7]]]:
            audit_sat(f,q,tests)
        for c in cnfs: audit_sat([c],q,tests)
        if q in (3,4):
            for c,d in combinations_with_replacement(cnfs,2):
                audit_sat([c,d],q,tests)
        print('q through',q,tests,flush=True)
    totals['cnf']=dict(tests)
    simple=Counter()
    for f in [[],[[1,1,1],[-1,-1,-1]],*[[c] for c in cnfs],[[1,-2,3],[2,-1,3]]]:
        G,m=compile_sat(f,3,True)
        read_graph(G,3,True)
        assert realize(G,[0]*len(G['b']))
        simple.update(graphs=1,classes=len(G['b']))
        for a in truth(f):
            p=witness(f,G,m,a)
            d=raw_pair(G,p,3)
            assert not any(d[m['base']:]) and decode(f,G,m,p)==a
            simple.update(pairs=1)
    totals['simple']=dict(simple)
    large=Counter()
    for q in (4,5,6,7):
        for f in [[],[[1,1,1],[-1,-1,-1]],[[1,-2,3],[2,-1,3]]]:
            G,m=compile_sat(f,q,True)
            read_graph(G,q,True)
            assert realize(G,[0]*len(G['b']))
            large.update(graphs=1,classes=len(G['b']))
            for a in truth(f):
                p=witness(f,G,m,a)
                d=raw_pair(G,p,q)
                assert not any(d[m['base']:]) and decode(f,G,m,p)==a
                large.update(pairs=1)
    totals['simple_large']=dict(large)
    save(out/'audit.json',totals)
    print(totals)

if __name__=='__main__':
    run(Path(sys.argv[1]))
