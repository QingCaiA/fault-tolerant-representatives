"""Check the polynomial construction, including cuts that split physical switches."""
import json,random
from itertools import combinations,permutations,product
from fractions import Fraction as Q
from math import comb,factorial
from physical import rank2,rankQ,union,Edge,check_id,submatrix,perfect,bycolor,dotrow,mu,G,rainbow,mass

def paired(r,w):
    C=list(range(1,1<<r)); full=(1<<len(C))-1
    U=rainbow(C)
    sides=[]
    def make(b):
        A=[Edge(f'{b}.{i}/'+e.u,f'{b}.{i}/'+e.v,e.h,e.c,i*(len(U)//2)+e.col) for i in range(r) for e in U]
        for i in range(w):
            for bit in (0,1):
                A.append(Edge(f'P{i}.{bit^b}',f'private{b}.{i}.{bit}',0,bit,len(A)//2))
        groups={}
        for x in bycolor(A):
            h,c=check_id(A,x)
            occ=frozenset(A[j].u for j in x if A[j].u.startswith('P'))
            z,(v,y)=groups.get((h,occ),(0,(10**6,())))
            groups[h,occ]=(z+Q(1,1<<c),min((c,x),(v,y)))
        return A,groups
    L,X=make(0);R,Y=make(1)
    M=[[int((h|t)==full and a.isdisjoint(b)) for t,b in Y] for h,a in X]
    assert rankQ(M)==len(set(map(tuple,M)))==len(X)==G(r)*2**w
    Z=0;best=(10**6,(),())
    for i,(u,(c,x)) in enumerate(X.values()):
        for j,(v,(d,y)) in enumerate(Y.values()):
            if M[i][j]:
                Z+=u*v
                best=min(best,(c+d,x,y))
    assert Z==mass(C,2*r,'rainbow')*Q(5,4)**w
    c,x,y=best
    assert c==2*r and {L[j].u for j in x}.isdisjoint({R[j].u for j in y})
    assert {L[j].v for j in x}.isdisjoint({R[j].v for j in y})
    assert (check_id(L,x)[0]|check_id(R,y)[0])==full
    return dict(r=r,w=w,rank=len(X),Z=str(Z),cost=c,left=x,right=y)

def problem(n):
    a=range(n)
    edges=list(combinations(a,2))+[(i,j+n) for i in a for j in a]+[(v,2*n) for v in range(2*n)]
    tag=[sum(1<<x for x in t)+(1<<(n+b)) for t in combinations(a,3) for b in a if b not in t]
    rows=[dotrow((1<<x)|(1<<y),tag) for x,y in edges]
    assert rank2(rows)==(4 if n==4 else 2*n-1)
    return edges,tag,rows

def physical(rows,model):
    E=[];couples=[]
    for j,h in enumerate(rows):
        k=len(E)
        a,b,c,d,e,f,g=(f'{j}/{i}' for i in range(7))
        if model=='square':
            E.extend([Edge(a,b,h,1),Edge(b,c,0,0),Edge(c,d,0,1),Edge(d,a,0,0)])
            couples.append(((k+1,k+3),(k,k+2)))
        else:
            E.extend([Edge(a,b,h,2,2*j),Edge(c,d,0,0,2*j),
                      Edge(e,b,h,2,2*j+1),Edge(f,g,0,0,2*j+1)])
            couples.append(((k+1,k+3),(k,k+3)))
            if j==0: assert len(list(bycolor(E)))==3
    return E,couples

def detect(E,M,full):
    V=[v for k in M for v in (E[k].u,E[k].v)]
    if len(V)!=len(set(V)):return 'conflict'
    if E[0].col>=0:
        if sorted(E[k].col for k in M)!=list(range(len(E)//2)):return 'color'
    elif len(V)!=len(E):return 'unsaturated'
    return 'good' if union(E[k].h for k in M)==full else 'miss'

def minimum(n):
    E,T,R=problem(n)
    full=(1<<len(T))-1
    chosen=[E.index((2*i,2*i+1)) for i in range(n//2)]
    if n%2:chosen.append(E.index((n-1,2*n)))
    if n in (4,5):chosen=[E.index((i,n+i)) for i in range(n-3)]
    assert union(R[k] for k in chosen)==full
    trials=0
    for k in range(len(chosen)):
        for U in combinations(R,k):
            assert union(U)!=full
            trials+=1
    return dict(n=n,trials=trials,minimum=2*len(chosen),units=chosen)
def weights(n):
    E,T,R=problem(n)
    full=(1<<len(T))-1
    # For n=4 only: each physical unit is independently enumerated on its graph.
    res={}
    for model in ['square','rainbow']:
        A,P=physical(R,model)
        d={0:Q(1)}
        for j,h in enumerate(R):
            local=A[4*j:4*j+4]
            if model=='rainbow':
                local=[Edge(e.u,e.v,e.h,e.c,e.col-2*j) for e in local]
            ids=list(perfect(local) if model=='square' else bycolor(local))
            nxt={}
            for x in ids:
                t,c=check_id(local,x)
                for u,z in d.items():
                    nxt[t|u]=nxt.get(t|u,0)+z/(1<<c)
            d=nxt
        z=Q(1,4) if model=='square' else Q(1,2)
        alt=sum((-1)**F.bit_count()*(1+z)**sum(h&F==0 for h in R) for F in range(full+1))
        assert alt==d[full]
        res[model]=str(alt)
    return res

def wedge(n,k,toss):
    E,T,R=problem(n)
    N=comb(n,2)
    full=(1<<len(T))-1
    # k centres and ordered red/blue pairs of endpoints.
    A=range(k);B=range(k,2*k);J=range(2*k,3*k)
    rng=random.Random(15879+n)
    if toss:
        for _ in range(2000):
            red=set(rng.sample(range(N),N//2))
            funcs=[p for p in permutations(A) if all(E.index((i,j)) in red
                and E.index((i+k,j)) not in red for i,j in zip(p,J))]
            if len(funcs)>=3:break
        assert len(funcs)>=3
    else:
        red={E.index((i,j)) for i in A for j in J}
        rest=[i for i in range(N) if i not in red and not (E[i][0] in B and E[i][1] in J)]
        red.update(rest[:N//2-len(red)])
        funcs=list(permutations(A))
    blue=set(range(N))-red
    assert min(len(red),len(blue))*3>=N
    fixed={E.index((i,n+k+i)) for i in A}
    fixed|={E.index((v,2*n)) for v in range(2*n) if v>=3*k and v not in range(n+k,n+2*k)}
    red|={i for i in range(N,len(E)) if rng.randrange(2)}
    cross=union(R[i] for i in red)&union(R[i] for i in range(len(E)) if i not in red)
    r=rank2(h&cross for h in R)
    assert r==2*n-1
    assert all(not (i in red) for i in blue)
    masks=[]
    for f in funcs:
        U=fixed|{E.index((i,j)) for i,j in zip(f,J)}|{E.index((i+k,j)) for i,j in zip(f,J)}
        masks.append(U)
    # Inspect every off-diagonal absence directly from original request incidences.
    for a,b in product(range(len(funcs)),repeat=2):
        U=(masks[a]&red)|(masks[b]-red)
        lost=full^union(R[t] for t in U)
        assert lost.bit_count()==sum(x!=y for x,y in zip(funcs[a],funcs[b]))
        for j,x,y in zip(J,funcs[a],funcs[b]):
            if x!=y:
                tag=(1<<j)|(1<<x)|(1<<(y+k))|(1<<(n+k+x))
                assert lost>>T.index(tag)&1
    table={}
    for model in ['square','rainbow']:
        edges,opts=physical(R,model)
        solutions=[{e for i,pair in enumerate(opts) for e in pair[int(i in U)]} for U in masks]
        for x in solutions:assert check_id(edges,sorted(x))==(full,2*len(masks[0]))
        for mode in ['whole','split']:
            cut={j for j in range(len(edges)) if (j//4 in red if mode=='whole' or j%4==0 else rng.randrange(2))}
            M=[[int(detect(edges,(x&cut)|(y-cut),full)=='good') for y in solutions] for x in solutions]
            assert all(v==int(i==j) for i,row in enumerate(M) for j,v in enumerate(row))
            assert rankQ(M)==len(funcs)
            table[model+'-'+mode]=len(funcs)
    return dict(n=n,units=len(E),tags=len(T),r=r,k=k,random=toss,rank=table,
                first_permutation=funcs[0],first_selected_units=sorted(masks[0]))

def balanced(n):
    E,T,R=problem(n)
    N=comb(n,2)
    low=10**9; ranks=set();count=0
    for a in range(1<<(N-1)):
        if 3*min(a.bit_count(),N-a.bit_count())<N:continue
        deg=[sum((a>>i)&1 for i,e in enumerate(E[:N]) if v in e) for v in range(n)]
        w=sum(x*(n-1-x) for x in deg)
        assert w*(2*n+1)>=4*a.bit_count()*(N-a.bit_count())
        low=min(low,w)
        cross=union(R[i] for i in range(N) if a>>i&1)&union(R[i] for i in range(N) if not (a>>i&1))
        ranks.add(rank2(h&cross for h in R));count+=1
    return dict(n=n,cuts=count,minimum_wedges=low,ranks=sorted(ranks))

def fixed(r,w):
    C=list(range(1,1<<r))
    q=len(C)
    labels=[dotrow(i+1,C) for i in range(q)]*2+[0]*w
    E,opts=physical(labels,'square')
    # Left contains all edges of the first bank and just edge 01 of every split square.
    side=set(range(4*q))|{4*i for i in range(2*q,2*q+w)}
    A=list(perfect(E))
    assert len(A)==2**len(labels)
    valid=[s for s in A if check_id(E,s)[0]==(1<<q)-1]
    counts=submatrix(E,valid,side)
    assert counts==(2**w*G(r),)*2
    def incidence(e):
        return sum(1<<(4*int(x.split('/')[0])+int(x.split('/')[1])) for x in (e.u,e.v))
    X=[incidence(e) for e in E]
    assert rank2(X[i] for i in side)+rank2(x for i,x in enumerate(X) if i not in side)-rank2(X)==w
    assert rank2(e.h for e in E)==r
    z=sum(Q(1,1<<check_id(E,s)[1]) for s in valid)
    if r:
        assert z==Q(5,4)**w*sum(u*Q(5,4)**(2*(2**(r-rank2(c for j,c in enumerate(C) if f>>j&1))-1))
                              for f,u in mu(C).items())
    else:assert z==Q(5,4)**w
    c,x=min((check_id(E,s)[1],s) for s in valid)
    assert c==2*r
    return dict(r=r,w=w,rank=counts[1],classes=counts[0],legal=len(valid),Z=str(z),cost=c,ids=x)

if __name__=='__main__':
    if not __debug__:raise RuntimeError('assertions required')
    print(json.dumps(dict(fixed=[fixed(r,w) for r in range(3) for w in range(1,4)],
        paired=[paired(r,w) for r in (1,2) for w in (1,2)],
        minimum=[minimum(i) for i in range(4,9)],weights4=weights(4),
        balanced=[balanced(i) for i in (4,5,6)],
        wedges=[wedge(9,3,False),wedge(12,4,False),wedge(15,5,True)]),indent=2))
