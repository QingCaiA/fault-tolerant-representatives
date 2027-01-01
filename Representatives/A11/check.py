"""Python 3.11+, stdlib. Run without -O. Currently no files written by this script."""
from hybrid import edge,pack,Outside,verify_parity,parts
from records import Row,Plan,blocks,verify,profile,powers,local_pool,solve,shortest
from itertools import product,combinations,permutations
import random,json
from functools import lru_cache
from collections import Counter
R=random.Random(101277)

def brute(M):
    @lru_cache(None)
    def gen(k,used):
        if k==len(M):return True
        return any(gen(k+1,used|set(e)) for e in M[k] if used.isdisjoint(e))
    return gen(0,frozenset())

def classify4():
    V=range(4); E=list(combinations(V,2)); graphs=[]
    for mask in range(64):
        g={e for j,e in enumerate(E) if mask>>j&1}
        if all(edge(x,y) in g or edge(y,z) in g or edge(z,w) in g or edge(x,w) not in g
               for x,y,z,w in permutations(V)):
            graphs.append((mask,g))
    found=[];extra=[]
    for (mx,X),(my,Y) in product(graphs,repeat=2):
        if (0,1) in X or (2,3) not in Y or any((0,j) not in X and (1,j) not in X for j in (2,3)):continue
        if brute([X,Y]):continue
        found.append((mx,my))
        for A,B in [(X,Y),(Y,X)]:
            for x,y in permutations(V,2):
                pin=lambda a:tuple(sorted(set(V)-{x,a})) in B
                if edge(x,y) in A or pin(y):continue
                extra.append((mx,my))
                assert any(pin(a) and edge(a,b) not in A and edge(b,y) not in A for a,b in permutations(set(V)-{y},2)
                           if a!=x and b!=x)
    assert len(found)==7 and set(extra)=={(12,33),(18,33)}
    return dict(cases=found,noncritical=len(extra))

def case6(extra):
    rows=[]; people=[]; labels=set()
    for i in range(3):
        people.append((2*i,2*i+1)); L=[2*i,2*i+1];labels.update(L)
        for p,t in product(L,repeat=2):
            on=(p==2*i if i==0 else t==2*i)
            for d in range(6):
                for s in ([[L[0]],[L[1]]] if on else [[]]):
                    rows.append(Row(len(rows),p,t,d,frozenset(s)))
                if on and d in ([0] if p==t else [5,4] if extra else [5]):
                    rows.append(Row(len(rows),p,t,d,frozenset(L)))
    X=blocks(rows,people)
    Y=[local_pool(b,labels) for b in X]
    ans=solve(Y,labels)
    wins=[[a for a in X[i] if set(people[i])<=a.tags] for i in range(3)]
    ct=0
    for xx in product(*wins):
        if len(set().union(*(a.uses for a in xx)))==6:
            verify(rows,people,sum((a.ids for a in xx),()),labels,set());ct+=1
    assert (len(rows),ct,ans['kind'])==((117,36,'YES') if extra else (114,0,'CUT'))
    if extra:verify(rows,people,ans['ids'],labels,set())
    else:assert ans['gap']==1
    return dict(records=len(rows),full=ct,pool=list(map(len,Y)),ans=ans)

def schedules(k,mode):
    words=('000','011','101','110') if mode=='A' else ('000','011','100','111')
    rows=[];people=[];L=set()
    for i in range(k):
        names=lambda bit,j: (i if j<2 else -1,j,bit)
        tags=frozenset([(i,0),(i,1)]);L.update(tags)
        p=10*i
        people.extend([list(range(p,p+9)),[p+9]])
        def add(a,b,d,name=None,tg=frozenset()):
            rows.append(Row(len(rows),a+p,b+p,d+p,tg,name))
        for j,w in enumerate(words):
            a=2*j+1; b=a+1
            for d in (0,9):add(0,a,d,names(w[0],0),tags)
            add(a,b,b,names(w[1],1))
            add(b,0,a,names(w[2],2))
            add(a,a,a);add(b,b,b)
        for d in (0,9):add(9,9,d)
    X=blocks(rows,people)
    assert all(len(x)==(8 if j%2==0 else 2) for j,x in enumerate(X))
    P=[local_pool(x,L) for x in X]
    assert [len(b) for b in P]==([6,2] if mode=='A' else [4,2])*k
    # Enumerate roots within each independent component in fixed ID order.
    comp=[]
    for i in range(k):
        roots=[(x.ids+y.ids,x.faults) for x,y in product(*X[2*i:2*i+2]) if not x.uses&y.uses]
        assert len(roots)==8
        for f in set().union(*(F for _,F in roots)):assert sum(f in F for _,F in roots)==4
        comp.append(roots)
    names=set().union(*(F for r in comp for _,F in r))
    bans=[set()]+[{f} for f in sorted(names)]
    opt=3 if mode=='A' else 2
    table=[sum((c[2*j][0] for c in comp),()) for j in ([0,1,2] if mode=='A' else [0,3])]
    for t in table:verify(rows,people,t,L,set())
    union=set()
    for ban in bans:
        a=solve(P,L,ban)
        assert a['kind']=='YES'
        verify(rows,people,a['ids'],L,ban)
        assert any(all(rows[x].name not in ban for x in t) for t in table)
        sol=sum((next(t for t,F in r if not F&ban) for r in comp),())
        verify(rows,people,sol,L,ban);union.add(sol)
    if k==1:
        exact=shortest(X,[(L,f) for f in bans])
        assert len(exact)==opt
    assert len(union)==(3 if k==1 else 2*k+2)
    return dict(k=k,mode=mode,nRows=len(rows),roots=8**k,queries=len(bans),lex_union=len(union),opt=opt,
                sample=table if k==1 else None)

def small():
    # An old minimum and two new minima.
    raw=[Row(0,0,0,0,frozenset('AB'),'f'),Row(1,0,0,0,frozenset('A'),'g'),
         Row(2,0,0,0,frozenset('B'),'h')]
    X=blocks(raw,[[0]])
    P=[local_pool(X[0],set('AB'))]
    req=[(set(L),set(B)) for L in ('A','B','AB') for B in ('','f','g','h')]
    for need,ban in req:
        s=solve(P,need,ban)
        assert (s['kind']=='YES')==(need!=set('AB') or ban!={'f'})
        if s['kind']=='YES':verify(raw,[[0]],s['ids'],need,ban)
    assert len(P[0])==len(shortest(X,req))==3
    # Cross-block simultaneous coverage plus a single shared resource.
    raw=[]
    for p in range(2):
        for d,L,f in [(0,'AB','x'),(p+1,'A','y'),(p+1,'B','z')]:
            raw.append(Row(len(raw),p,p,d,frozenset(L),f))
    X=blocks(raw,[[0],[1]])
    for L in powers('AB'):
        for f in ('','x','y','z'):
            a=solve(X,set(L),set(f))
            verify(raw,[[0],[1]],a['ids'],L,set(f))
    return dict(after_deletion=len(P[0]),joint=16)

def verify_cut(n,M,G,D,r):
    from hybrid import sparse_classes
    ranks=list(map(sparse_classes,M)); W=[(2,parts(D,g,True)) for g in G]
    goal=sum(k for k,_ in ranks)+2*len(G); spare=max(0,n-goal); goal+=spare
    assert goal==r['goal']
    K=set(tuple(a) if isinstance(a,list) else a for a in r['source'])
    assert 'src' in K and 'sink' not in K
    cap=sum(('v',a) in K for a in range(n))
    for j,(k,C) in enumerate(ranks+[(spare,[tuple(range(n))] if spare else [])]+W):
        if ('b',j) not in K:cap+=k
        for a,U in enumerate(C):
            if ('c',j,a) in K:assert all(('v',x) in K for x in U)
            elif ('b',j) in K:cap+=spare if j==len(M) else 1
    assert cap==r['flow']<goal

def test(n,M,G,D=None):
    D=sorted(D if D is not None else range(n))
    r=pack(n,M,G,D); h=r['kind']
    if h=='YES':
        assert all(e in g for e,g in zip(r['sparse']+r['pairs'],M+G))
        assert r.get('edit',0)<=3
    if h=='CUT':verify_cut(n,M,G,D,r)
    if h=='PARITY':assert verify_parity(n,M,G,D,r)
    assert brute(M+G)==(h=='YES')
    return r

def densegraph(V):
    p=[R.randrange(4) for _ in V]
    return {(a,b) for a,b in combinations(V,2) if (p[a],p[b]) not in [(0,0),(1,1),(2,3),(3,2)]}

def runs():
    freq=Counter(); sample={}
    for j in range(2200):
        d=R.randrange(1,5); e=R.randrange(1,4); n=2*d+e
        k=R.randrange(1,e+2); ranks=[R.randrange(1,3) for _ in range(k)]
        H=[]
        for a in ranks:
            if a==1:H.append({(x,) for x in range(n) if R.randrange(2)} or {(0,)})
            else:
                S=[R.randrange(4) for _ in range(n)]
                H.append({(x,y) for x,y in combinations(range(n),2) if S[x]!=S[y] and min(S[x],S[y])>0} or {(0,1)})
        D=list(range(n-R.randrange(e+1)))
        G=[densegraph(D) for _ in range(d)]
        r=test(n,H,G,D);freq[r['kind']]+=1
    # Both possible and impossible changes from a locked base for every d.
    for d in range(1,6):
        n=2*d+1
        for count in range(1,2*d,2):
            for a in range(0,2*d):
                for val in [0,1]:
                    b=[val]+[int(x>=count) for x in range(2*d)]
                    G=[{(x,y) for x,y in combinations(range(n),2) if b[x]==b[y]} for _ in range(d)]
                    H=[{(0,),(a+1,)}]
                    r=test(n,H,G)
                    key='STEP' if r.get('move') else r['kind']
                    freq[key]+=1
                    if d==3 and count==3 and key not in sample:sample[key]=dict(bits=b,opts=sorted(H[0]),result=r)
    assert freq['STEP'] and freq['PARITY'] and freq['CUT']
    return freq,sample

def front_test():
    ct=0
    for _ in range(250):
        X=[Plan((j,),frozenset(x for x in range(3) if R.randrange(2)),frozenset(),
                frozenset(y for y in range(4) if R.randrange(2))) for j in range(R.randrange(1,9))]
        obs=[(frozenset(s),f) for s in powers(range(3)) for f in [-1,0,1,2,3]]
        def cov(x):return {i for i,(s,f) in enumerate(obs) if x.uses<=s and f not in x.faults}
        goal=set().union(*map(cov,X)); P=local_pool(X,set())
        assert set().union(*map(cov,P))==goal
        assert next(len(a) for a in powers(X) if set().union(*map(cov,a))==goal)==len(P)
        ct+=1
    return ct

def old_boundaries():
    # Known failure of arbitrary pair graphs, and a pair of incompatible supports.
    G=[{(x,y) for x in (0,1) for y in range(2,8)}|{(4,6)}, {(2,3),(0,1)}, {(4,5),(2,5)}, {(6,7),(3,7)}]
    H=[{(0,1),(2,3)},{(0,2),(1,3)}]
    assert brute(G) and not brute(H)
    for n,M,A in [(8,[],G),(4,H,[])]:
        try:pack(n,M,A)
        except Outside:continue
        raise AssertionError('outside class')
    # A second failure if arbitrary sparse bases are allowed.
    g=set(combinations(range(4),2))-{(2,3),(0,2)}
    assert brute([H[0],g])
    assert (2,3) not in g and all(len(set(c))==1 for c in parts(range(4),g,True))
    return 'OUTSIDE x2'

def raw_pairs(d,val):
    # A pure record realization: one rank-one job plus d private-vendor pairs.
    V=list(range(2*d+1)); rows=[]; P=[[0]]
    bits=[val]+[int(t>=3) for t in range(2*d)] if d>=2 else [val,0,1]
    rows.append(Row(0,0,0,0,frozenset('AB')))
    rows.append(Row(1,0,1,0,frozenset('ABQ'),'f'))
    for i in range(d):
        u=2*i+1
        P.append([u,u+1])
        for p,t in product(P[-1],V):
            vendor=u+(bits[t]^(p-u))
            rows.append(Row(len(rows),p,t,vendor,frozenset('AB')))
            if t==0:rows.append(Row(len(rows),p,t,vendor,frozenset('AB'),'f'))
    X=blocks(rows,P)
    Y=[local_pool(b,set('ABQ')) for b in X]
    count=[]
    for need in ('AB','ABQ'):
        for f in ('','f'):
            r=solve(Y,set(need),set(f),list(range(1,d+1)),{('t',t) for t in V})
            ans=val==1 and not f
            assert (r['kind']=='YES')==ans
            if ans:verify(rows,P,r['ids'],need,set(f))
            if d<=3:
                n=0
                for c in product(*X):
                    if any(set(f)&x.faults for x in c) or not set(need)<=set().union(*(x.tags for x in c)):continue
                    if len(set().union(*(x.uses for x in c)))!=len(V):continue
                    verify(rows,P,sum((x.ids for x in c),()),need,set(f));n+=1
                assert bool(n)==ans
            else:n=None
            count.append([need,f,r['kind'],n,r.get('ids')])
    return dict(d=d,val=val,raw=len(rows),pool=list(map(len,Y)),checks=count)

def sharp():
    # One sparse swap and exactly three pair changes from a particular weak solution.
    def graph(color):
        bits=[color,0,0,0,1,1,1]
        return {p for p in combinations(range(7),2) if bits[p[0]]==bits[p[1]]}
    G=[graph(0),graph(0),graph(1)]; M=[{(0,),(2,)}]
    H=[(1,4),(2,3),(5,6)]
    assert test(7,M,G)['kind']=='YES'
    repairs=[(s,es) for s in M[0] for es in product(*G) if len(set(s).union(*es))==7]
    assert repairs and all(s==(2,) and all(e!=x for e,x in zip(es,H)) for s,es in repairs)
    return dict(count=len(repairs),old=H,new=repairs[0])

if __name__=='__main__':
    if not __debug__:raise SystemExit('assertions required')
    report=dict(four=classify4(),six=[case6(False),case6(True)],schedule=[schedules(k,m)
        for k in [1,2,6,20] for m in 'AB'],small=small(),front=front_test(),boundary=old_boundaries(),hybrid=runs(),
        sharp=sharp(),mixed_raw=[raw_pairs(d,v) for d in (2,3,6) for v in (0,1)])
    print(json.dumps(report,ensure_ascii=False,indent=1,sort_keys=True))
