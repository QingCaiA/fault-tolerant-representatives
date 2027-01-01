"""Exhaust all raw assignments of the two four-center examples and verify the two bijections."""
from itertools import product
edges=[(0,0),(1,0),(1,1),(0,1)]
def inspect(row,sign):
    slots=[]
    enabled=True
    bans=set()
    for side,(v,x,e,z,p) in enumerate(row):
        i=edges[e][side]
        mark=e==next(t for t,a in enumerate(edges) if a[side]==i)
        slots.append(('r',side,v,x))
        if p==0:
            slots.append(('s',e,(1^z^sign[e]) if side else z))
        elif p==1 and mark:
            slots.append(('r',side,i,1-z))
        else:
            slots.append(('private',side,e,z,p))
        if v!=i or (x!=z and not (p==1 and mark)):
            enabled=False
        if p:
            bans.add(p)
    if len(set(slots))<4:
        return None
    return frozenset((row[0][2],f) for f in range(3)
                     if enabled and row[0][2]==row[1][2] and f not in bans)
def flip(row,side):
    out=list(row)
    i,x,e,z,p=out[side]
    out[side]=(i,x^(e==0),e,z^(e==0),p)
    return tuple(out)
side=list(product(range(2),range(2),range(4),range(2),range(3)))
a,b=[0]*4,[1,0,0,0]
queries={q:0 for q in product(range(4),range(3))}
for row in product(side,repeat=2):
    ans=inspect(row,a)
    if any(inspect(flip(row,h),b)!=ans or flip(flip(row,h),h)!=row for h in (0,1)):
        raise ValueError('bijection')
    for q in ans or ():
        queries[q]+=1
if any(value!=(34 if q[1]==0 else 14) for q,value in queries.items()):
    raise ValueError('row count')
print(len(side)**2, list(queries.values()))
