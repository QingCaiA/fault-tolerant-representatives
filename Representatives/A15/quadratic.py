"""Quadratic induced subgraph construction for blocks of bounded complement degree."""
from itertools import combinations
from pathlib import Path
import json
from mimic import pieces,decimate,oracle,graph,response
from blossom import maximum

def sparse_ports(V,E,t):
    I=V-set(range(t))
    W=[I|{i for i in range(t) if not (s>>i&1)} for s in range(1<<t)]
    test=oracle(E,'blossom')
    yes=[U for U in W if test(U)]
    # Only boundary edges need be minimal. Direct terminal edges can stay.
    D=set(E)
    for e in E:
        if not e[0]<t<=e[1]: continue
        D.remove(e)
        test=oracle(D,'blossom')
        if not all(test(U) for U in yes if e[0] in U):
            D.add(e)
    port={e for e in D if e[0]<t<=e[1]}
    h=set(range(t))
    for U in yes:h.intersection_update(U)
    for i in range(t):
        count=sum(a==i for a,b in port)
        if yes and count>t-len(h)+(1 if i in h else -1):
            raise ValueError('rank bound violated')
    assert len(port)<=max(1,t*(t-1))
    return port

def quadratic(t,blocks,edges,d):
    K,_,F=decimate(t,t,blocks,edges)
    C=pieces(t,blocks)
    V=set(range(t)).union(*(C[i] for i in K+F))
    E=sorted({tuple(sorted((x,y))) for x,y in edges if x in V and y in V})
    if d<0:raise ValueError('d')
    if any(sum(tuple(sorted((x,y))) not in set(E) for y in W-{x})>d
           for i,W in enumerate(C) if i in K+F for x in W):raise ValueError('not dense')
    cross=sparse_ports(V,E,t)
    R={y for x,y in cross}
    for i in K+F:
        rest=C[i]-R
        if len(rest)>=2*d+2:
            if len(rest)%2==0:
                M=maximum(rest,E)
                if len(M)*2!=len(rest):raise RuntimeError('dense fill')
                for e in M[d:]:V.difference_update(e)
            else:
                # Every even residual must have at least 2d+2 vertices.
                M=maximum(rest,E)
                if len(M)*2!=len(rest)-1:raise RuntimeError('odd fill')
                for e in M[d:]:V.difference_update(e)
    b=t+max(1,t*(t-1))+(2*d+1)*max(t+1,t+t*(t-1)//2)
    assert len(V)<=b
    return V,sorted(cross),b

def stress():
    from random import Random
    from collections import Counter
    rnd=Random(171701)
    stats=Counter()
    for index in range(248):
        d=index%3
        t=rnd.randrange(6)
        blocks=[rnd.randrange(1,5) for _ in range(rnd.randrange(4))]+[t+2*d+4]
        E=[p for p in combinations(range(t),2) if rnd.random()<.2]
        for W in pieces(t,blocks):
            left={x:d for x in W}
            for x,y in combinations(sorted(W),2):
                if min(left[x],left[y]) and rnd.random()<.38:
                    left[x]-=1;left[y]-=1
                else:E.append((x,y))
            E+=[(a,x) for a in range(t) for x in sorted(W) if rnd.random()<.25]
        V,P,b=quadratic(t,blocks,E,d)
        U=set(range(t+sum(blocks)))
        a=response(U,E,t)
        assert a==response(V,E,t)
        test=oracle(E,'blossom')
        assert all(int(test(V-{i for i in range(t) if s>>i&1}))==v for s,v in enumerate(a))
        stats.update(dict(graphs=1,queries=len(a),input_vertices=len(U),output_vertices=len(V),
                          shrinks=int(len(V)<len(U)),surviving_cross=len(P)))
    # Every incident edge must survive in this family.
    for t in range(2,8):
        B=[];E=[]
        for a,b in combinations(range(t),2):
            x=t+sum(B)
            B.append(2);E.extend([(a,x),(x,x+1),(b,x+1)])
        V,P,_=quadratic(t,B,E,0)
        assert len(P)==t*(t-1) and len(V)==t*t
        stats['sharp_graphs']+=1
    return dict(stats,passed=True)

if __name__=='__main__':
    import sys
    if not __debug__:raise RuntimeError('run without -O')
    if len(sys.argv)==1:
        print(json.dumps(stress(),indent=2,sort_keys=True))
    else:
        x=json.loads(Path(sys.argv[1]).read_text('utf8'))
        if x['c']!=x['t']:raise ValueError('c=t required')
        V,P,b=quadratic(x['t'],x['blocks'],x['edges'],x['d'])
        ids,E=graph(V,x['edges'])
        print(json.dumps(dict(n=len(V),t=x['t'],bound=b,original_ids=ids,edges=E,ports=P),indent=2))
