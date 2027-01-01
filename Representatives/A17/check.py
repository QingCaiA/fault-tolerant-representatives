"""Exercise the construction on small graphs, paths, repeated edges and seeded instances."""
from itertools import combinations
from random import Random
from routes import plan,certify

def verify(seq):
    edges=dict(enumerate(seq))
    P,stats=plan(edges)
    slots=certify(edges,P)
    if len(slots)>len(edges) or stats["maximum"]>7*(3*stats["a"]+2):
        raise ValueError("bounds")
    return stats["cuts"]

count=cuts=0
for n in range(1,7):
    E=list(combinations(range(n),2))
    for mask in range(1<<len(E)):
        cuts+=verify([e for i,e in enumerate(E) if mask>>i&1])
        count+=1
rng=Random(435)
for n in (31,100,213):
    cuts+=verify([(i,i+1) for i in range(n)])
    count+=1
    for _ in range(10):
        E=[tuple(rng.sample(range(n),2)) for _ in range(2*n)]
        cuts+=verify(E+E[:30])
        count+=1
print("graphs",count,"cuts",cuts)
