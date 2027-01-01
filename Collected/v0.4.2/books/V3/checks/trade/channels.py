"""Independent checks of information lower bounds and concrete encoder extension."""
from itertools import product, combinations
from collections import Counter
from model import Market, least_k, least_bits, bits, div, assign
from check import save_or_check

def raw(M):
    # No assumed axis count or ordering of batches. Derive safe choices,
    # test all subsets and tabulate feasible triples by raw leaf functions.
    rows=M.rows
    masks=[e.used for e in rows]
    safe=[]
    for i,e in enumerate(rows):
        good=[j for j,w in enumerate(masks) if masks[i].isdisjoint(w)]
        if good and not set.intersection(*(set(masks[j]) for j in good)):safe.append(e)
    # A minimum cover cannot need a redundant choice under an upper bound.
    covers=[]
    for n in range(1,len(safe)+1):
        for S in combinations(safe,n):
            if any(set(T)<=set(S) for T in covers):continue
            if not set.intersection(*(set(e.used) for e in S)):covers.append(S)
    assert len(covers)==2**M.p
    # Minimum support per group obtained from the three actual endpoints/interior.
    costs={}
    for S in covers:
        need={e.name for e in S}
        best=0
        for g in M.groups:
            gg={e.name for e in rows if e.group==g}
            tables=[gg&set(M.weights({h:s if h==g else 0 for h in M.groups})) for s in (-1,0,1)]
            best+=min(len(t) for t in tables if need&gg<=t)
        costs[S]=best
    calls=0
    result=[]
    for L,R in product(range(1,5),repeat=2):
        ks={}
        for S in covers:
            # The local alphabet is indexed by the actual local set of names.
            # By independent renamings the first symbol of each side is 0.
            pairs=[]
            for side in range(2):
                inputs=list(dict.fromkeys(e.parts[side] for e in S))
                pairs.append(tuple(inputs.index(e.parts[side]) for e in S))
            left,right=pairs
            best=len(S)
            for X in product(range(L),repeat=max(left)):
                l=[(0,*X)[i] for i in left]
                for Y in product(range(R),repeat=max(right)):
                    r=[(0,*Y)[i] for i in right]
                    # All groups have disjoint surviving successor sets on a common query.
                    # Thus the private state count is the largest collision class.
                    best=min(best,max(Counter(zip(l,r)).values()))
                    calls+=1
            ks[S]=best
        for u in range(M.p+1):
            v=min(k for S,k in ks.items() if costs[S]<=M.base+u)
            a=M.m-sum(sorted(M.ks,reverse=True)[:u])
            assert v==least_k(a,a,u,L,R)
            result.append([u,L,R,v])
    return {'batches':M.ks,'covers':len(covers),'encodings':calls,'min_K':result}

def matching(a,b,d,K,L,R):
    # Test for a system of distinct representatives on individual slots.
    slots=list(product(range(K),range(L),range(R)))
    neigh={'L':[x for x in slots if x[2]==0],
           'R':[x for x in slots if x[1]==0],'D':slots}
    labels='L'*a+'R'*b+'D'*d
    used={}
    def extend(j,seen):
        for s in neigh[labels[j]]:
            if s in seen:continue
            seen.add(s)
            if s not in used or extend(used[s],seen):
                used[s]=j
                return True
        return False
    return all(extend(j,set()) for j in range(len(labels)))

def check_grid():
    count=0
    for a,b,d in product(range(6),repeat=3):
        labels=[i+str(j) for i,n in zip('LRD',(a,b,d)) for j in range(n)]
        for K,L,R in product(range(1,5),repeat=3):
            test=matching(a,b,d,K,L,R)
            assert test==(K>=least_k(a,b,d,L,R))
            if test:
                slots=assign(labels,K,L,R)
                assert len(set(slots.values()))==len(labels)
                assert all((g[0]!='L' or not s[2]) and (g[0]!='R' or not s[1]) for g,s in slots.items())
            count+=1
    return count

def check_bits():
    count=0
    for a,u,K in product(range(1,33),range(17),range(1,14)):
        cap=bits(2*a+u)
        best=min(i+j for i,j in product(range(cap+1),repeat=2) if least_k(a,a,u,1<<i,1<<j)<=K)
        assert best==least_bits(a,u,K)
        count+=1
    return count

def monitor(M):
    # Original successful histories only. A full three-key set is one common dead class.
    rows=M.rows
    W=[e.used for e in rows]
    effect=[frozenset(j for j,y in enumerate(W) if x.isdisjoint(y)) for x in W]
    work=[]
    for L,R in [(1,1),(2,1),(2,3),(5,5),(8,9),(10,14),(32,32)]:
        K=max(div(7*M.m+1,min(L,R)),div(14*M.m+1,L+R-1),div(len(set(effect)),L*R))
        free=set(product(range(K),range(L),range(R)))
        codes={frozenset():(0,0,0)}
        free.remove((0,0,0))
        enc=[{},{}]
        for kind in 'LRD':
            for e,t in zip(rows,effect):
                if t in codes:continue
                if (e.group[0] if e.role=='A' else 'D')!=kind:continue
                opts=[s for s in free if kind=='D' or (kind=='L' and s[2]==0) or (kind=='R' and s[1]==0)]
                s=min(opts,key=lambda v:(v[1:]==(0,0),v))
                codes[t]=s
                free.remove(s)
        assert len(set(codes.values()))==len(set(effect))==len(codes)
        back={s:t for t,s in codes.items()}
        for e,t in zip(rows,effect):
            for i,x in enumerate(e.parts):
                assert enc[i].setdefault(x,codes[t][i+1])==codes[t][i+1]
        for e,t in zip(rows,effect):
            k=codes[t][0]
            assert back[k,enc[0][e.parts[0]],enc[1][e.parts[1]]]==t
        work.append([L,R,K])
    return work

def overlap(n,family):
    M=Market([n],family=family)
    A=[e for e in M.rows if e.role=='A' and e.j==0]
    assert set().union(*(e.parts[0] for e in M.rows)) & set().union(*(e.parts[1] for e in M.rows))=={'y3'}
    for e in M.rows:
        nxt=[f.used for f in M.rows if e.used.isdisjoint(f.used)]
        assert bool(nxt and not set.intersection(*(set(w) for w in nxt)))==(e in A)
    # Exact state cost from all physically safe covers.
    plans=[]
    for j in range(1,len(A)+1):
        for S in combinations(A,j):
            if set.intersection(*(set(e.used) for e in S)):continue
            labels=[e.group[0] for e in S]
            plans.append(tuple(labels.count(c) for c in 'LRD'))
    out=[]
    for u in range(M.p+1):
        choices=[]
        for t in range(u+1):
            for T in combinations(family,t):
                a=n+1-len(set().union(*T))
                choices.append((a,a,t))
        for L,R in product(range(1,4),repeat=2):
            want=min(least_k(*s,L,R) for s in choices)
            assert want==min(least_k(*s,L,R) for s in plans if s[2]<=u)
        cover=any(a==1 for a,b,d in choices)
        possible=any(d<=u and matching(a,b,d,1,1,u+2) for a,b,d in plans)
        assert cover==possible
        out.append([u,cover,min(sum(s) for s in choices)])
    return dict(n=n,sets=family,result=out)

def split_variants(M):
    result=[]
    for span in (1,3):
        parts={}
        for e in M.rows:
            l,r=map(set,e.parts)
            if 'y3' in r:
                r.remove('y3')
                l.add('y3')
            if e.role=='B' and e.group=='R0' and e.j<=span:
                z=f'zL.L0.{e.j}'
                l.remove(z)
                r.add(z)
            assert l.isdisjoint(r) and l|r==e.used
            if e.role=='A':assert (l,r)==e.parts
            parts[e.name]=(frozenset(l),frozenset(r))
        assert set().union(*(x for x,y in parts.values()))&set().union(*(y for x,y in parts.values()))=={
            f'zL.L0.{t}' for t in range(1,span+1)}
        for side in range(2):
            bs=[parts[e.name][side] for e in M.rows if e.role=='B']
            assert len(set(bs))==len(bs) and not set(bs)&{parts[e.name][side] for e in M.rows if e.role=='A'}
        prev=parts['A.L0.0']
        nxt=[name for name,v in parts.items() if all(a.isdisjoint(b) for a,b in zip(prev,v))]
        assert set(nxt)=={f'B.L0.{t}' for t in range(1,4)}|{f'B.R0.{t}' for t in range(1,span+1)}
        result.append(nxt)
    return result

if __name__=='__main__':
    r={'raw':[raw(Market(k)) for k in ([1],[2],[2,1])],
       'matching_tests':check_grid(),'bit_tests':check_bits(),
       'audit':[monitor(Market(k)) for k in ([1],[2],[2,1],[3,2,1])],
       'overlap':[overlap(4,[[1,2],[2,3],[3,4]]),overlap(3,[[1,2],[2],[1]])],
       'split_variants':[split_variants(Market(k)) for k in ([2],[2,1])]}
    save_or_check('channels.json',r)
    print('PASS leaf codes',sum(x['encodings'] for x in r['raw']),'matching',r['matching_tests'],'bits',r['bit_tests'])
