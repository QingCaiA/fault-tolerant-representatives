"""Emit four- and six-slot witnesses as UTF-8 JSON, with the roles 01,23,45 fixed."""
import json, sys
from itertools import permutations,product
from pathlib import Path
from exchange import graphs, possible_pair, eligible

if not __debug__:
    raise SystemExit("Run with assertions enabled")

def encode(t, bits, h):
    return dict(masks=list(t),bits=''.join(map(str,bits)),modes=''.join(map(str,h)))

def four():
    E,G=graphs(4)
    res=[]
    for i,X in G.items():
        if not eligible(X,4):continue
        for j,Y in G.items():
            if (2,3) not in Y or possible_pair(X,Y,range(4)):continue
            for tail in product((0,1),repeat=3):
                b=(0,)+tail
                h=(1^b[1],b[2]^b[3])
                if all((b[u]^b[v])==k for A,k in zip((X,Y),h) for u,v in A):
                    res.append(encode((i,j),b,h))
                    break
            else: raise AssertionError('no implication witness')
    assert len(G)==34 and len(res)==7
    return res

def six():
    E,G=graphs(6)
    V=set(range(6))
    xs=[m for m,g in G.items() if eligible(g,6)]
    ys=[m for m,g in G.items() if (2,3) in g]
    zs=[m for m,g in G.items() if (4,5) in g]
    splits=[(i,j,tuple(sorted(V.difference(i,j)))) for i,j in product(E,repeat=2)
            if set(i).isdisjoint(j)]
    result=[]; screened=0
    for i in xs:
        X=G[i]
        y0=[j for j in ys if not possible_pair(X,G[j],(0,1,2,3))]
        z0=[k for k in zs if not possible_pair(X,G[k],(0,1,4,5))]
        for j,k in product(y0,z0):
            Y,Z=G[j],G[k]
            screened+=1
            if any(u in X and v in Y and w in Z for u,v,w in splits):continue
            hx=1 ^ int((0,1) in X) ^ int((0,2) in X) ^ int((1,2) in X)
            b=(0,)+tuple(1^hx^int((0,t) in X) for t in range(1,6))
            h=(hx,b[2]^b[3],b[4]^b[5])
            assert all(((u,v) in M)==((b[u]^b[v])==q)
                       for M,q in zip((X,Y,Z),h) for u,v in E)
            result.append(encode((i,j,k),b,h))
    assert len(G)==924 and len(result)==17 and screened==18256
    return dict(number_of_graphs=len(G),candidate_list_lengths=[len(xs),len(ys),len(zs)],
                candidate_triples=len(xs)*len(ys)*len(zs),after_pair_tests=screened,
                assignments_per_triple=len(splits),labelled=result)

def make():
    s=six()
    reps={}
    for r in s['labelled']:
        b=r['bits']
        if r['modes'][0]=='1': kind='** **'
        else:
            p,q=sum(map(int,b[2:4])),sum(map(int,b[4:6]))
            if p==q==1:kind='01 01'
            elif 1 in (p,q):kind='00 01'
            elif p==q:kind='00 00'
            else:kind='00 11'
        reps.setdefault(kind,[]).append(r['masks'])
    s['orbits']=[dict(type=t, size=len(g), members=sorted(g)) for t,g in sorted(reps.items())]
    return dict(schema=1,mask_order="lexicographic, 01 is the least significant bit",
                four=four(),six=s)

if __name__=='__main__':
    dest=Path(sys.argv[1]) if len(sys.argv)==2 else Path(__file__).resolve().parents[1]/'evidence/exchange.json'
    if len(sys.argv)>2: raise SystemExit("Use at most one output path")
    doc=make()
    dest.write_bytes((json.dumps(doc,indent=2,sort_keys=True)+'\n').encode('utf8'))
    print("Four-slot failures:",len(doc['four']))
    print("Six-slot failures:",len(doc['six']['labelled']))
    print("Orbit sizes:",sorted(t['size'] for t in doc['six']['orbits']))
