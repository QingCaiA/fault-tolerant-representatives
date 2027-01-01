"""Deterministic checks on edge IDs. No third party packages. Run without -O."""
from collections import Counter,defaultdict
from dataclasses import dataclass
from fractions import Fraction as Q
from itertools import combinations,product
from math import prod
import json

def rank2(A):
    base={}
    for x in A:
        while x:
            i=x.bit_length()
            if i not in base:
                base[i]=x
                break
            x ^= base[i]
    return len(base)

def rankQ(mat):
    B={}
    for row in mat:
        a=list(map(Q,row))
        for i in range(len(a)):
            if a[i]:
                if i not in B:
                    B[i]=[x/a[i] for x in a]
                    break
                a=[x-a[i]*y for x,y in zip(a,B[i])]
    return len(B)

def union(xs):
    y=0
    for x in xs:y |= x
    return y

def dotrow(a,C):
    return sum(((a & c).bit_count()%2)<<j for j,c in enumerate(C))

def flats(C):
    r=rank2(C)
    assert C and max(C)<2**r
    full=(1<<len(C))-1
    S={full}
    for a in range(1,1<<r): S |= {x & ~dotrow(a,C) for x in S}
    return S

def mu(C):
    D={}
    for f in sorted(flats(C)):
        D[f]=-sum(v for g,v in D.items() if g&f==g) if f else 1
    return D

def gauss(r,j):
    return prod((2**r-2**i) for i in range(j))//prod((2**j-2**i) for i in range(j))
def G(r):return sum(gauss(r,j) for j in range(r+1))

@dataclass(frozen=True)
class Edge:
    u: str
    v: str
    h: int
    c: int
    col: int=-1
    def weight(self):return Q(1,1<<self.c)

def rainbow(C):
    """One component. Both banks use the same RIGHT names V_i. Colors are 0-based."""
    q=(1<<rank2(C))-1
    rights={f'V{i}':dotrow(i+1,C) for i in range(q)}
    A=[]
    def color(u,v,s,t):
        c=len(A)//2
        assert u!=s and v!=t
        for x,y in [(u,v),(s,t)]:
            A.append(Edge(x,y,rights.get(y,0),2*int(y in rights),c))
    for b in range(2):
        P=f'B{b}/'
        for i in range(q-1):color(P+f'L{i}',P+f'U{i}a',P+f'L{i+1}',P+f'U{i}b')
        for i in range(q):color(P+f'W{i}',P+f'D{i}',P+f'L{i}',f'V{i}')
    assert max(Counter(e.u for e in A).values())<=3
    assert all(sum(e.v==v for e in A)==2 for v in rights)
    assert len({(e.u,e.v) for e in A})==len(A)
    return A
def bycolor(A):
    def dfs(i,X,Y,vec):
        if i==len(A):
            yield tuple(vec)
            return
        for k in (i,i+1):
            e=A[k]
            if e.u not in X and e.v not in Y:
                yield from dfs(i+2,X|{e.u},Y|{e.v},vec+[k])
    yield from dfs(0,set(),set(),[])

def rail(C,N=1):
    q=1<<rank2(C)
    A=[]
    for b in range(N):
        P=f'{b}/'
        for i in range(q):A.append(Edge(P+f'L{i}',P+f'R{i}',dotrow(i,C),2*int(i>0)))
        for side in 'LR':
            for i in range(q-1):
                for a in [i,i+1]: A.append(Edge(P+side+str(a),P+side+'mid'+str(i),0,0))
        if b:A.append(Edge(f'{b-1}/R{q-1}',P+'L0',0,0))
    assert max(Counter(x for e in A for x in (e.u,e.v)).values())<=3
    return A
def perfect(A):
    adj=defaultdict(list)
    for k,e in enumerate(A):
        adj[e.u].append((k,e.v));adj[e.v].append((k,e.u))
    def dfs(free,chosen):
        if not free:
            yield tuple(sorted(chosen))
            return
        v=min(free)
        for k,u in adj[v]:
            if u in free:yield from dfs(free-{v,u},chosen+[k])
    yield from dfs(set(adj),[])

def check_id(A,ids):
    assert len(set(ids))==len(ids)
    ends=[v for k in ids for v in (A[k].u,A[k].v)]
    assert len(set(ends))==len(ends)
    if A[0].col>=0:
        assert sorted(A[k].col for k in ids)==list(range(len(A)//2))
    else:assert set(ends)=={v for e in A for v in (e.u,e.v)}
    return union(A[k].h for k in ids),sum(A[k].c for k in ids)

def profiles(A,ids):
    vals=[(*check_id(A,x),x) for x in ids]
    assert len({x for h,c,x in vals})==len(vals)
    assert union(1<<k for h,c,x in vals for k in x)==(1<<len(A))-1
    return vals

def mass(C,N,kind):
    r=rank2(C)
    q=(1<<r)-1
    def factor(f):
        k=2**(r-rank2(c for i,c in enumerate(C) if (f>>i)&1))-1
        z=Q(1,4)
        return 1+k*z if kind=='rail' else q*q+2*q*k*z+k*(k-1)*z*z
    return sum(u*factor(f)**N for f,u in mu(C).items())

def merge(C,N,kind,vals):
    full=(1<<len(C))-1
    dp={0:(Q(1),0,(),1)}
    for _ in range(N):
        nd={}
        for h,(w,c,x,num) in dp.items():
            for t,d,y in vals:
                h2=h|t
                z=w*Q(1,1<<d)
                if h2 in nd:
                    old,p,a,b=nd[h2]
                    p,a=min((p,a),(c+d,x+(y,)))
                    nd[h2]=(old+z,p,a,b+num)
                else:nd[h2]=(z,c+d,x+(y,),num)
        dp=nd
    assert sum(z[3] for z in dp.values())==len(vals)**N
    if N>=rank2(C):assert {full^h for h in dp}==flats(C)
    w,c,x,num=dp[full]
    assert mass(C,N,kind)==w
    return w,c,x,num,dp

def identity_totals(C,N,kind):
    r=rank2(C)
    A=rainbow(C) if kind=='rainbow' else rail(C)
    vals=profiles(A,bycolor(A) if kind=='rainbow' else perfect(A))
    q=(1<<r)-1
    if kind=='rainbow':
        assert Counter(c for _,c,_ in vals)==Counter({0:q*q,2:2*q*q,4:q*(q-1)})
        for h,c,ids in vals:
            # Recompute from the covered right endpoints, without stored masks.
            assert h==union(dotrow(int(A[k].v[1:])+1,C) for k in ids if A[k].v.startswith('V'))
    else:assert len(vals)==q+1
    w,c,x,num,dp=merge(C,N,kind,vals)
    H=[check_id(A,a) for a in x]
    assert union(h for h,_ in H)==(1<<len(C))-1 and sum(z for _,z in H)==c
    if len(C)==q: assert c==2*r
    if N>=r:
        M=[[int((a|b)==(1<<len(C))-1) for a in dp] for b in dp]
        assert len(set(map(tuple,M)))==rankQ(M)==len(flats(C))
    return dict(C=C,N=N,model=kind,component_edges=len(A),component_solutions=len(vals),
                legal=num,Z=str(w),cost=c,ids=x,states=len(dp))

def direct(C,N,kind):
    if kind=='rail':
        A=rail(C,N); M=list(perfect(A))
        assert len(M)==2**(rank2(C)*N)
        assert all(all(A[k].u.split('/')[0]==A[k].v.split('/')[0] for k in s) for s in M)
    else:
        U=rainbow(C)
        A=[Edge(f'{i}/'+e.u,f'{i}/'+e.v,e.h,e.c,i*(len(U)//2)+e.col) for i in range(N) for e in U]
        M=list(bycolor(A))
    assert len(set(M))==len(M)
    vals=[(*check_id(A,x),x) for x in M]
    full=(1<<len(C))-1
    good=[(c,x) for h,c,x in vals if h==full]
    z=sum(Q(1,1<<c) for c,x in good)
    assert z==mass(C,N,kind)
    best,ids=min(good)
    assert best==2*rank2(C)
    # count precisely the extra assignments to supporting edges
    def hits(x,j):return sum((A[k].h>>j)&1 for k in x)
    claimed=sum(Q(prod(hits(x,j) for j in range(len(C))),1<<c) for c,x in good)
    odd=sum(Q(2**sum(hits(x,j)-1 for j in range(len(C))),1<<c) for c,x in good)
    return dict(model=kind,C=C,N=N,total=len(M),legal=len(good),Z=str(z),one_claim=str(claimed),
                odd_claim=str(odd),cost=best,global_ids=ids)
def submatrix(A,sets,side):
    # Index only those partial choices occurring in genuine solutions.
    pairs={(tuple(k for k in s if k in side),tuple(k for k in s if k not in side)) for s in sets}
    assert len(pairs)==len(sets)
    rows={x for x,y in pairs};cols={y for x,y in pairs}
    M=[[int((x,y) in pairs) for y in cols] for x in rows]
    return len(set(map(tuple,M))),rankQ(M)
def cut_audit(C,kind):
    A=rainbow(C) if kind=='rainbow' else rail(C)
    m=list(bycolor(A) if kind=='rainbow' else perfect(A))
    # This local rank ignores services, which are taken care of by reserved components.
    d=len(A);hist=Counter()
    if d<=16:
        for b in range(1,1<<(d-1)):
            ab=submatrix(A,m,{k for k in range(d) if b>>k&1})
            assert ab[1]>=2
            hist[ab]+=1
    # Every split is detected by an adjacent pair of selectable options.
    # Check this directly for the first two ranks, including all splits of 20 edges.
    tested=0
    if d<=20:
        neighbors=[]
        for i,e in enumerate(A):
            mask=0
            for j,f in enumerate(A):
                if i!=j and (e.u in (f.u,f.v) or e.v in (f.u,f.v) or (e.col>=0 and e.col==f.col)):
                    assert any(i in x for x in m) and any(j in x for x in m)
                    assert all(i not in x or j not in x for x in m)
                    mask|=1<<j
            neighbors.append(mask)
        for b in range(1,1<<(d-1)):
            t=b
            while t:
                lo=t&-t
                if neighbors[lo.bit_length()-1]&~b:break
                t^=lo
            assert t
            tested+=1
    def local(side):
        return len({(tuple(k for k in s if k in side),union(A[k].h for k in s if k in side)) for s in m})
    peak=0
    if kind=='rainbow':
        q=(1<<rank2(C))-1
        half=len(A)//2
        for b in range(2):
            S=set()
            for i in range(q):
                T=[q-1+i]+([i] if i<q-1 else [])
                for u in T:
                    S.update([b*half+2*u,b*half+2*u+1])
                    # Left profiles include only the occupied crossing endpoints and the hit mask.
                    inside={v for k in S for v in (A[k].u,A[k].v)}
                    out={v for k,e in enumerate(A) if k not in S for v in (e.u,e.v)}
                    keys={(frozenset(v for k in s if k in S for v in (A[k].u,A[k].v) if v in inside&out),
                           union(A[k].h for k in s if k in S)) for s in m}
                    peak=max(peak,len(keys))
    else:
        peak=max(local(set(range(k))) for k in range(1,d))
    assert peak<=1<<rank2(C)
    return dict(model=kind,r=rank2(C),checked_splits=tested,cuts=sum(hist.values()),split_min_rank=min((b for a,b in hist),default=None),
                peak=peak,hist={f'{a},{b}':n for (a,b),n in sorted(hist.items())})

if __name__=='__main__':
    if not __debug__:raise RuntimeError('assertions required')
    T=[[1],[1,2,3],[1,2,4,7],list(range(1,8)),list(range(1,16))]
    summary=[];cuts=[];raw=[]
    for kind in ['rainbow','rail']:
        for C in T:
            r=rank2(C)
            N=3*(r+(len(flats(C))-1).bit_length())
            summary.append(identity_totals(C,N,kind))
            if r<=3:cuts.append(cut_audit(C,kind))
        for r,N in ([(1,3),(2,2),(3,2)] if kind=='rainbow' else [(1,3),(2,4),(3,4)]):
            raw.append(direct(list(range(1,1<<r)),N,kind))
    print(json.dumps(dict(summary=summary,cuts=cuts,direct=raw),indent=2))
