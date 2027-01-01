"""Independent replay. Generate connected forbidden components, not four-point tests.
For each X and Y reject all possible Z repairs simultaneously by a bit vector.
This program never imports the producer, the old checker or a SAT solver.
"""
import json,sys
from itertools import combinations, permutations, product
from pathlib import Path

if not __debug__:
    raise SystemExit("Run with assertions enabled")

def parts(v):
    for k in range(len(v)+1):
        for a in combinations(v,k):
            yield frozenset(a)

def generate(n):
    V=tuple(range(n))
    E=list(combinations(V,2))
    bit={(u,v):1<<i for i,edge in enumerate(E) for u,v in permutations(edge)}
    def forbidden(U):
        if not U:
            yield 0
            return
        root=min(U)
        for more in parts(U-{root}):
            C=more|{root}
            choices=[sum(bit[e] for e in combinations(C,2))]
            if len(C)>=3:
                for T in parts(more):
                    if T:
                        choices.append(sum(bit[u,v] for u in T for v in C-T))
            for suffix in forbidden(U-C):
                for a in choices:yield suffix|a
    full=(1<<len(E))-1
    gs={full^m for m in forbidden(frozenset(V))}
    # Under restriction to the tested vertices an isolated forbidden
    # edge at 01 can come from a larger bipartite component.
    X=[m for m in gs if not m&bit[0,1] and
       all(m&(bit[0,x]|bit[1,x]) for x in range(2,n))]
    Y=[m for m in gs if m&bit[2,3]]
    return E,bit,X,Y,gs

def four():
    E,b,X,Y,G=generate(4)
    assert len(G)==34
    comp={b[e]:b[tuple(set(range(4))-set(e))] for e in E}
    return {(x,y) for x,y in product(X,Y)
            if not any(x&a and y&z for a,z in comp.items())}

def six():
    E,b,X,Y,G=generate(6)
    Z=[m for m in G if m&b[4,5]]
    assert (len(G),len(X),len(Y),len(Z))==(924,194,681,681)
    # Bit j stands for candidate Z[j]. A bit survives iff no allocation repairs it.
    supports={b[e]:sum(1<<j for j,z in enumerate(Z) if z&b[e]) for e in E}
    all_z=(1<<len(Z))-1
    splits=[(b[e],b[f],b[tuple(set(range(6))-set(e)-set(f))])
            for e,f in product(E,E) if not set(e)&set(f)]
    assert len(splits)==90
    remaining=set(); after=0
    for x in X:
        for_y={b[e]:0 for e in E}; pair_test={v:0 for v in for_y}
        for a,c,d in splits:
            if x&a:
                for_y[c]|=supports[d]
                if c==b[2,3] or d==b[4,5]:
                    pair_test[c]|=supports[d]
        for y in Y:
            repaired=pair_repaired=0
            for u in for_y:
                if y&u:
                    repaired|=for_y[u]
                    pair_repaired|=pair_test[u]
            after+=(all_z^pair_repaired).bit_count()
            live=all_z^repaired
            while live:
                t=live&-live
                remaining.add((x,y,Z[t.bit_length()-1]))
                live-=t
    assert after==18256
    return remaining,E,b

def check_rows(items,universe,n):
    edges=list(combinations(range(n),2))
    masks=[tuple(r['masks']) for r in items]
    assert len(masks)==len(set(masks)) and set(masks)==universe
    for obj,t in zip(items,masks):
        b,h=tuple(map(int,obj['bits'])),tuple(map(int,obj['modes']))
        assert len(t)==len(h)==n//2 and len(b)==n and b[0]==0
        assert set(b+h)<={0,1}
        for j,(m,k) in enumerate(zip(t,h)):
            assert ((b[2*j]^b[2*j+1])==k)==(j!=0)
            for i,(u,v) in enumerate(edges):
                allowed=bool(m&(1<<i))
                parity=(b[u]^b[v])==k
                if n==6:assert allowed==parity
                else:assert not allowed or parity
            if n==6 and j:
                weight=sum(b[:2])+sum(b[2*j:2*j+2])
                assert 0<weight<4 and (weight==2 or h[0]==h[j]==0)
        assert sum(b)%2!=sum(h)%2

def orbits(doc,full,E,bit):
    G=[p for p in permutations(range(6))
       if set(p[:2])=={0,1} and set(p[2:4]) in ({2,3},{4,5})]
    assert len(G)==16
    def action(t,p):
        x,y,z=[sum(bit[p[i],p[j]] for k,(i,j) in enumerate(E) if m&(1<<k))
               for m in t]
        return (x,z,y) if p[2]>3 else (x,y,z)
    used=set()
    for item in doc:
        raw=[tuple(g) for g in item['members']]
        assert len(set(raw))==len(raw)==item['size']
        assert not used.intersection(raw)
        assert {action(raw[0],p) for p in G}==set(raw)
        def classify(x):
            types=['*' if x&bit[0,j] and x&bit[1,j] else
                   '0' if x&bit[0,j] else '1' for j in range(2,6)]
            return ''.join(types[:2])+' '+''.join(types[2:])
        assert item['type']==min(classify(x) for x,y,z in raw)
        used.update(raw)
    assert used==full and sorted(row['size'] for row in doc)==[1,2,2,4,8]

if __name__=='__main__':
    if len(sys.argv)>2:raise SystemExit("Use at most one input path")
    path=Path(sys.argv[1]) if len(sys.argv)==2 else Path(__file__).resolve().parents[1]/'evidence/exchange.json'
    d=json.loads(path.read_text('utf8'))
    assert d['schema']==1 and d['mask_order']=='lexicographic, 01 is the least significant bit'
    t=d['six']
    assert t['candidate_triples']==89969634 and t['after_pair_tests']==18256
    assert t['candidate_list_lengths']==[194,681,681] and t['assignments_per_triple']==90
    assert t['number_of_graphs']==924
    small=four();full,E,bit=six()
    check_rows(d['four'],small,4)
    check_rows(t['labelled'],full,6)
    orbits(t['orbits'],full,E,bit)
    print("PASS. Independent forbidden component enumeration and simultaneous Z elimination.")
    print("Four slots:",len(small),"Six slots:",len(full),"Orbit sizes: 1 2 2 4 8")
    print("All parity, implication and anchor balance checks passed.")
