"""Standard library, Python 3.11+. Exact local checks and factored all-history audit."""
from itertools import product, permutations, combinations
from collections import defaultdict, Counter
from math import prod
import json, argparse

def mat_rank(rows,p=1000003):
    # A nonzero minor in this field gives a rational rank lower bound.
    piv={}
    for row in rows:
        w=[int(x)%p for x in row]
        for i in range(len(w)):
            s=w[i]
            if not s: continue
            if i not in piv:
                z=pow(s,-1,p)
                piv[i]=[x*z%p for x in w]
                break
            w=[(x-s*y)%p for x,y in zip(w,piv[i])]
    return len(piv)

def occ(L):
    T=defaultdict(list)
    for a in product(*L):
        if len(set(a))==len(a):
            T[frozenset(a)].append(a)
    return dict(T)

def compare(L,D,pred):
    # No filtering of the original product by a proposed set of accepted rows.
    assert set(D)==set(pred)
    for s in pred:
        assert sorted(D[s])==sorted(a for a in permutations(sorted(s))
                                    if all(x in u for x,u in zip(a,L)))

def plus(s,x):
    return frozenset((*s,x))

def pair(B):
    return list(combinations(B,2))

def dot(a,b):
    return sum(x*y for x,y in zip(a,b))
def dis(Y,X):
    return [[int(not (x&y)) for x in X] for y in Y]
def trans(M):
    return list(zip(*M))
def safe(x,ys):
    n=[y for y in ys if not (x&y)]
    return bool(n) and not frozenset.intersection(*n)
def counts(T,seq):
    return sum(len(T[x]) for x in seq)
def code(s):
    return ','.join(map(str,sorted(s)))

def check(m,save=None):
    assert m>=3
    A=tuple(range(3));B=tuple(range(3,6));C=tuple(range(6,6+m))
    e=m+6;q=m+7
    L=[A,B,C+(e,),A+B+(e,q)]
    raw=occ(L)
    GG=[frozenset(r) for r in product(A,B,C,(e,))]
    DD=[frozenset((*a,*b)) for a,b in
        [*product(pair(A),[(j,) for j in B]),*product([(i,) for i in A],pair(B))]]
    X=GG+[plus(d,u) for d,u in product(DD,(e,)+C)]
    T=[frozenset(r) for r in product(A,B,C+(e,),(q,))]
    compare(L,raw,X+T)
    E=(0,1,2);F=(3,4,5,6);L0=[E,E+F,E+F]
    raw0=occ(L0)
    good=[plus(p,a) for p,a in product(pair(F),E)]
    bad=[plus(p,b) for p,b in product(pair(E),F)]
    active=good+bad
    iso=frozenset(E)
    compare(L0,raw0,active+[iso])
    assert {x for x in X if safe(x,X+T)}==set(GG)=={x for x in X if safe(x,X)}
    assert all(safe(t,X) for t in T)
    # Every failing leaf constraint remains even when a q history is available.
    for x in set(X)-set(GG):
        assert any(len(set(p)-x)==1 for p in [A,B])
    assert {x for x in raw0 if safe(x,raw0)}==set(good)
    assert not any(not x&iso for x in raw0)
    assert all(any(not x&y for y in active) for x in active)
    N=dis(X,X);U=dis(X,T); R=dis(active,active)
    # Signed functions obtained by solving D-values from the actual P histories.
    H=[]
    for a,b in product(A,B):
        h=[int(x in GG and a in x and b in x) for x in X]
        for y,row in zip(X,N):
            if e in y:continue
            pos=[i for i,x in enumerate(X) if e in x and x not in GG and row[i]]
            assert len(pos)==1
            j=pos[0];target=-sum(h[i] for i,x in enumerate(X) if x in GG and row[i])
            assert h[j] in [0,target]
            h[j]=target
        assert sum(h)==4-3*m and max(map(abs,h))==m-1
        assert all(dot(r,h)==0 for r in N)
        H.append(h)
    # Check every permissible local pair and ban, by an independent identity scan.
    # Each term describes the full class of original identities with that footprint.
    hist=0
    for Y,menu in [(X+T,raw),(list(raw0),raw0)]:
        for y in [frozenset()]+Y:
            for b in [None]+sorted(set.union(*map(set,menu))):
                block=y|({b} if b is not None else set())
                for s,ids in menu.items():
                    v=not (s&block)
                    assert all(v==all(i not in block for i in z) for z in ids)
                hist+=1
    v=len(X);t=len(T);w=mat_rank(N);h=mat_rank(H)
    assert (v,t,w,h)==(27*m+18,9*(m+1),v-9,9)
    assert mat_rank(U)==t and mat_rank([a+b for a,b in zip(N,U)])==v
    assert mat_rank([*N,*trans(U)])==v
    # Ban contrasts in the ordinary-history block.
    Lh=[[dot([int(z in x)*u for x,u in zip(X,r)],a) for a in H]
        for z in range(q) for r in N]
    assert mat_rank(Lh)==h
    assert mat_rank(R)==len(active)==30
    # g_F for each of the 18 possible safe auxiliary footprints.
    gs=[]
    for u in good:
        a,=u.intersection(E);b,c=sorted(u.intersection(F));d,f=sorted(set(E)-u)
        signs={u:1,frozenset((a,d,b)):-1,frozenset((a,f,c)):-1,iso:1}
        assert set(signs)<=set(raw0) and sum(signs.values())==0
        assert all(sum(x for s,x in signs.items() if z in s)==0 for z in E+F)
        gs.append(signs)
    # A local q-free factor meets at most two exceptions (owner, current ban).
    # A q already in yesterday's record cannot be used in today's candidate.
    zero_classes=0
    for owner,ban in product([None,0,1,2],[None,0,1,2,3,'q']):
        i=next(i for i in range(3) if i!=owner and i!=ban)
        assert all(dot(row,f)==0 for f in H for row in N)
        zero_classes+=1
    # All bad-side columns in the isolated sector span the base name constraints.
    def marg(xx):
        z=[]
        for i in range(3):z.extend(int(j in xx[i]) for j in range(q))
        return z+[int(any(q in s for s in xx))]
    seq=[marg([x if i==k else X[0] for i in range(3)]) for k in range(3) for x in X+T]
    o=mat_rank(seq)
    assert o==3*q+1
    # Vary both the omitted E name and the selected F name on non-G columns.
    extra=mat_rank([[(int(b in u)-int(b in iso))*sum(H[0])**3 for b in E+F] for u in bad])
    assert extra==len(E+F)-1
    # Numerical values from the sizes of the direct summands, not a global SVD.
    l=mat_rank([a+b for a,b in zip(N,U)])
    tp=t+w-l
    rq=3*t*w*w+3*h*(2*t*w-tp*tp)
    rn=v**3-h**3
    total=(rn+rq)*mat_rank(R)+o+extra
    groups=len(gs)*len(H)**3
    Z=total-groups*(m**3-1)
    J=Z+m**3-1
    p=counts(raw,X);u=counts(raw,T);p0=counts(raw0,raw0)
    assert (p,u,p0)==(9*(5*m+4),9*(m+1),90)
    rows=(p**3+3*u*p*p)*p0
    footprints=(v**3+3*t*v*v)*len(raw0)
    n=3*q+1+len(E+F)
    # Concrete causal choices in the original menu. The table strategy is
    # quantified separately via the contrast witnesses and equality of statistics.
    policy={}
    requests=[None]+[(i,j) for i in range(3) for j in range(q)]+[(3,j) for j in E+F]+['q']
    def pick(sets,i,b,avoid=frozenset()):
        return next(s for s in sets if not (s&avoid) and
                    (not isinstance(b,tuple) or i!=b[0] or b[1] not in s))
    def recover(xs):
        assert sum(q in x for x in xs[:3])<=1
        return [list(raw[x][0]) for x in xs[:3]]+[list(raw0[xs[3]][0])]
    assert len(requests)==n+1
    for b in requests:
        own=None if b=='q' else (b[0] if isinstance(b,tuple) and b[0]<3 else 0)
        xs=[pick(T if i==own else GG,i,b) for i in range(3)]+[pick(good,3,b)]
        first=recover(xs)
        answers={}
        for c in requests:
            ys=[pick(X,i,c,xs[i]) for i in range(3)]+[pick(active,3,c,xs[3])]
            second=recover(ys)
            assert all(not (set(a)&set(z)) for a,z in zip(first,second))
            answers[str(c)]=second
        policy[str(b)]={'day1':first,'day2':answers}
    if save:
        obj=dict(m=m,shared_q=q,lists=L,tail=L0,ordinary=[code(x) for x in X],
                 local_ids={code(x):a for x,a in raw.items()},tail_ids={code(x):a for x,a in raw0.items()},
                 H=H,tail_signs=[{code(x):s for x,s in g.items()} for g in gs],original_policy=policy)
        with open(save,'w',encoding='utf8') as f:json.dump(obj,f,ensure_ascii=False,separators=(',',':'))
    return dict(m=m,n=n,slots=15,ordinary_id=p,q_id=u,tail_id=p0,original_ids=rows,occupancies=footprints,
                physical_history_tests=(n+1)*(1+rows*(n+1-15)),merged_tests=(n+1)*(1+footprints),
                local_tests=hist,exception_patterns=zero_classes,policy_paths=len(requests)**2,
                ordinary=v,owner=t,rank_N=w,rank_U=mat_rank(U),rank_pair=l,intersection=tp,
                rank_L=mat_rank(Lh),tail_rank=mat_rank(R),opening_increment=o+extra,
                ordinary_rank=rn,owner_rank=rq,rank_all=total,groups=groups,group_size=m**3,
                forced_at_q=groups*m**3,Z=Z,J=J,gap=J-Z)
if __name__=='__main__':
    if not __debug__:raise SystemExit('Use Python without -O.')
    ap=argparse.ArgumentParser()
    ap.add_argument('--m',nargs='+',type=int,default=[3,4,5,8])
    ap.add_argument('--save',help='Optional path for the local data and original policy of the first example')
    args=ap.parse_args()
    print(json.dumps([check(m,args.save if i==0 else None) for i,m in enumerate(args.m)],indent=2))

