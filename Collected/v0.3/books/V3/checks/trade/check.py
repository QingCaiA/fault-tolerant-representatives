"""Rebuild all physical columns, test fixed tables and reconstruct a small policy."""
from pathlib import Path
from itertools import product
import sys, json
from model import Market, compile_policy, least_k
BASE=Path(__file__).resolve().parent
if not __debug__: raise RuntimeError("Run without -O")

def rank(rows,n):
    # Integer matrix reduced over a prime field. Only the lower bound is used.
    p=1009
    piv={}
    for mask in sorted(rows):
        r=[mask>>i & 1 for i in range(n)]
        for i in range(n):
            if not r[i]:continue
            if i not in piv:
                inv=pow(r[i],-1,p)
                piv[i]=[x*inv%p for x in r]
                break
            c=r[i]
            r=[(a-c*b)%p for a,b in zip(r,piv[i])]
    return len(piv)

def inspect(ks):
    M=Market(ks)
    rows=M.rows
    W=[e.used for e in rows]
    n=len(W)
    assert n==22*M.m+20*M.p and len(set(W))==len(M.index)==n
    assert all(not a<=b for a in W for b in W if a!=b)
    assert all(e.parts[0] and e.parts[1] and e.parts[0].isdisjoint(e.parts[1]) for e in rows)
    union=[set().union(*(e.parts[i] for e in rows)) for i in range(2)]
    assert union[0]&union[1]=={'y3'}
    assert M.index['B.L0.1'].used & M.index['B.R0.2'].used == {'y3'}
    Q=M.queries
    hist=[frozenset()]+W
    def mask(pred):return sum(1<<j for j,w in enumerate(W) if pred(w))
    def ids(S):return [j for j in range(n) if S>>j&1]
    avoid=[mask(lambda w:q not in w) for q in Q]
    rest=[mask(w.isdisjoint) for w in hist]
    old=set(rest)
    assert len(old)==20*M.m+20*M.p+2
    low=sum(1<<j for j,e in enumerate(rows) if e.price==1)
    safe={i for i in range(n) if all(rest[1+i]&a for a in avoid)}
    assert safe=={i for i,e in enumerate(rows) if e.role=='A' and e.j==0}
    assert all(not(rest[i+1]&rest[j+1]) for i in safe for j in safe if i!=j)
    columns={r&a for r in rest for a in avoid}
    lists={s:ids(s) for s in columns}
    rk=rank(columns,n)
    assert rk==n-len(M.groups)
    # Check every group perturbation against all original contexts.
    for g in M.groups:
        v=M.weights({h:int(h==g) for h in M.groups})
        diff=[v.get(e.name,0)-2 for e in rows]
        assert any(diff) and all(sum(diff[j] for j in js)==0 for js in lists.values())
    # The complete list of 3^G support patterns is feasible for small families.
    # All linear constraints follow from the direction checks above.
    census=None
    if len(M.groups)<=9:
        census=[0,0,0]
        all_safe=sum(1<<i for i in safe)
        for signs in product((-1,0,1),repeat=len(M.groups)):
            weights=M.weights(dict(zip(M.groups,signs)))
            keep=sum(1<<j for j,e in enumerate(rows) if e.name in weights)
            assert all((s&keep)!=0 for s in columns if s)
            ok=all(a&keep&all_safe for a in avoid)
            census[0]+=1
            if ok:
                census[1]+=1
                if len(weights)==M.base:census[2]+=1
                assert len(weights)>=M.base
        assert census[2]==1
    stats={}
    for u in range(M.p+1):
        for nested in (False,True):
            v,groups=M.plan(u,nested)
            keep=sum(1<<i for i,e in enumerate(rows) if e.name in v)
            assert min(v.values())>0 and len(v)==M.base+u*(1+nested)
            for z,js in lists.items():
                assert sum(v.get(rows[j].name,0) for j in js)==2*len(js)
                k=z&keep
                assert bool(z)==bool(k) and bool(z&low)==bool(k&low)
                if z:
                    m=(k&low) or k
                    e=rows[(m&-m).bit_length()-1]
                    assert e.price==min(rows[j].price for j in js) and e.name in v
            # Single-ban mass vector, union of surviving resources and effects.
            vec=set()
            for r in rest:
                used=set().union(*(W[j] for j in ids(r&keep)))
                assert mask(lambda w:w<=used)==r
                vec.add(tuple((r&q).bit_count() for q in avoid))
            assert len(vec)==len(old)==len({r&keep for r in rest})
            assert len({rest[i+1]&keep for i in ids(keep)}|{keep})==len(v)+1
            if nested and u:
                assert set(M.plan(0)[0])<set(v)
            if nested:continue
            # Isolated blocker vectors on deployed local projections.
            loc=[]
            for side in range(2):
                parts={e.parts[side] for e in rows if e.name in v}
                def isolated(x):return frozenset(y for y in parts if not x.isdisjoint(y))
                names={}
                for g in groups:
                    x=M.index[f'A.{g}.0'].parts[side]
                    assert names.setdefault(isolated(x),x)==x
                loc.append([len(parts),len({isolated(x) for x in parts}|{frozenset()})])
                assert loc[-1]==[10*M.m+18*M.p+u+1,7*M.m+18*M.p+u+5]
            a=(len(groups)-u)//2
            for L,R in [(1,1),(2,2),(a,a+1)]:
                K=least_k(a,a,u,L,R)
                weights,slots,enc,f,s=compile_policy(M,u,K,L,R)
                assert set(slots)==set(groups)
                for q,(first,key) in f.items():
                    e=M.index[first]
                    assert first in weights and q not in e.used and e.price==1
                    assert key[1:]==(enc[0][e.parts[0]],enc[1][e.parts[1]])
                    assert key[0]<K and key[1]<L and key[2]<R
                    for r in Q:
                        b=M.index[s[key][r]]
                        assert b.name in weights and b.price==2
                        assert r not in b.used and not e.used&b.used
            stats[u]=dict(support=len(v),active=[a,a,u],deployment=len(v)+1,local=loc)
    return dict(batches=ks,rows=n,queries=len(Q),columns=(n+1)*len(Q),
        impossible=sum(not (r&q) for r in rest for q in avoid),
        distinct=len(columns),rank=rk,original_states=len(old),census=census,plans=stats)

def example():
    M=Market([2])
    data={'batches':[2],'units':'Twice the weight. Missing means deleted. - means no ban.',
          'rows':{e.name:[e.price,*[sorted(x) for x in e.parts]] for e in M.rows}}
    for u,K,L,R in [(0,2,2,2),(1,1,2,2)]:
        w,slots,enc,f,s=compile_policy(M,u,K,L,R)
        def defaults(m):return {'-':m[None],**{q:v for q,v in m.items() if q and v!=m[None]}}
        data[str(M.base+u)]={'bounds':[K,L,R],'twice_weight':w,'slots':slots,
            'leaf_maps':[[[sorted(x),v] for x,v in t.items()] for t in enc],
            'first':defaults(f),'second':{'/'.join(map(str,k)):defaults(m) for k,m in s.items()}}
    return data

def save_or_check(name,data):
    p=BASE/name
    if '--record' in sys.argv:p.write_text(json.dumps(data,ensure_ascii=False,indent=2)+'\n',encoding='utf8')
    assert json.loads(p.read_text(encoding='utf8'))==json.loads(json.dumps(data)),name

if __name__=='__main__':
    results=[inspect(k) for k in ([1],[2],[3],[2,1],[3,2,1])]
    save_or_check('finite.json',results)
    save_or_check('example.json',example())
    print('PASS physical instances:',len(results),'original columns:',sum(r['columns'] for r in results))
