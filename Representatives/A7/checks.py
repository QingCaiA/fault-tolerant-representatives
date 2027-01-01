"""Direct original-row audit, profile witnesses, and tripartite matching tests."""
from pathlib import Path
import sys,json
sys.path.insert(0,str(Path(__file__).resolve().parent))
from priced import Plan,solve
from collections import Counter
from itertools import combinations,combinations_with_replacement,product
from fractions import Fraction
import random

def binary(rows):
    return [[(0,None,0),(v,z,c)] for v,z,c in rows]

def brute(groups,z):
    # Cost and every winner's support directly from original identities.
    full={}
    for js in product(*(range(len(g)) for g in groups)):
        t=fee=s=0
        for i,j in enumerate(js):
            x,tag,c=groups[i][j]
            if z is not None and tag==z: break
            if j: s|=1<<i
            t^=x
            fee+=c
        else:
            if t not in full or fee<full[t][0]: full[t]=(fee,{s})
            elif fee==full[t][0]: full[t][1].add(s)
    return full

def audit(groups,width,h):
    p=Plan(groups)
    exact=p.exact()
    cuts=[sum(1<<i for i in e) for F in p.requirements().values() for e in F]
    h['menus']+=1
    h['strictly_improved']+=int(len(p.B)>len(exact))
    h['loss']+=int(bool(p.delta))
    wins=[]
    for z in dict.fromkeys(p.Z+['red','blue']):
        h['scenarios']+=1
        full=brute(groups,z)
        wins.extend(r[1] for r in full.values())
        for B in (p.B,exact):
            tbl=p.table(z,B)
            pot={k:r[0] for k,r in tbl.items()}
            assert {k^p.offset:v for k,v in pot.items()}=={k:v[0] for k,v in full.items()}
            for u in range(1<<width):
                ans=p.answer(z,u,B,tbl)
                p.verify(z,u,ans,B,pot)
                if B is p.B: h['success' if ans['ok'] else 'failure']+=1
                assert ans['ok']==(u in full)
                if ans['ok']:
                    s=sum(j<<i for i,j in enumerate(ans['rows']))
                    assert Fraction(ans['price'])==full[u][0] and s in full[u][1]
    smallest=len(groups)
    for b in range(1<<len(groups)):
        h['subsets']+=1
        true=all(any((s&b)==s for s in E) for E in wins)
        predicted=all(b&e for e in cuts) and p.enough_free([i for i in p.free if (1<<i)&b])
        assert true==predicted
        if true: smallest=min(smallest,b.bit_count())
    assert len(exact)==smallest

def tight(d,r,ds):
    rows=[]
    name=lambda i:['red','blue'][i] if i<2 else 'z'+str(i)
    offset=0
    for i,t in enumerate(ds):
        rows.extend((1<<j,name(i),0) for j in range(offset,offset+t))
        offset+=t
    for j in range(offset,r):
        rows.extend((1<<j,z,0) for z in ('red','blue'))
    for x in range(1,1<<(d-r)):
        rows.extend((x<<r,z,2) for z in ('red','blue'))
    offset=0
    for i,t in enumerate(ds):
        for x in range(1<<(d-r)):
            for y in range(1,1<<t):
                rows.append(((x<<r)^(y<<offset),None,3))
        offset+=t
    p=Plan(binary(rows))
    assert p.d==d and p.r==r and p.delta=={name(i):t for i,t in enumerate(ds)}
    assert len(p.B)==len(rows)==p.bound
    # Every free row is exposed by its coordinate, every paid row by a singleton cut.
    for i in p.free:
        assert not p.enough_free(set(p.free)-{i})
    demands={next(iter(c)) for F in p.requirements().values() for c in F if len(c)==1}
    assert demands==set(p.paid)
    return len(rows)

def parts(n,lo=1):
    yield ()
    for i in range(lo,n+1):
        for p in parts(n-i,i): yield (i,)+p

def graph_case(m,E):
    assert all({e[a] for e in E}==set(range(m)) for a in range(3))
    v=lambda a,j:1<<(m*a+j)
    C=1<<(3*m)
    rows=[(v(a,j),str(a),0) for a in range(3) for j in range(m)]
    rows+=[(C^v(0,i)^v(1,j)^v(2,k),None,1) for i,j,k in E]
    rows+=[(v(0,i)^v(0,j),None,1) for i,j in list(combinations(range(m),2))[:2*m+2]]
    p=Plan(binary(rows))
    assert p.d==3*m+1
    b=p.exact()
    t=next(k for k in range(m,len(E)+1) if any(
        all(len({e[a] for e in X})==m for a in range(3)) for X in combinations(E,k)))
    assert len(b)==5*m+2+t and ((len(b)<=2*p.d)==(t==m))
    return dict(d=p.d,edges=E,cover=t,optimum=len(b),budget=2*p.d,chosen=sorted(b))

def tests():
    h=Counter()
    rows=list(product((1,2,3),(None,'red','blue'),(0,1,2)))
    for k in range(4):
        for v in combinations_with_replacement(rows,k):
            audit(binary(v),2,h)
    seed=161919
    rng=random.Random(seed)
    other=Counter()
    for k in range(240):
        W=rng.randint(1,5)
        groups=[]
        for _ in range(rng.randint(1,8)):
            g=[(rng.randrange(1<<W),None,0)]
            if rng.randrange(10):
                g.append((rng.randrange(1<<W),rng.choice([None,'red','blue','green']),
                         rng.choice([0,0,1,2,Fraction(1,3),Fraction(3,2)])))
            groups.append(g)
        audit(groups,W,other)
    profiles=[]
    for d in range(7):
        for r in range(d+1):
            worst=0
            for ds in parts(r):
                n=tight(d,r,ds)
                profiles.append([d,r,ds,n])
                worst=max(worst,n)
            assert worst==r+(1<<d)+(1<<(d-r))-2
    E=[(i,i,i) for i in range(2,6)]+[(0,0,0),(0,1,1),(1,0,1),(1,1,0)]
    tripartite=[graph_case(6,E),graph_case(6,E+[(1,1,1)])]
    return dict(exhaustive=h,seed=seed,random=other,profiles=profiles,tripartite=tripartite,
                example=solve(dict(groups=binary([(1,'red',1),(2,'red',1),(1,'blue',1),
                        (2,'blue',1),(3,'red',1),(3,'blue',1)]),exact=True,queries=[['red',3]])))

if __name__=='__main__':
    if not __debug__: raise SystemExit("assertions required")
    print(json.dumps(tests(),indent=2,ensure_ascii=False))
