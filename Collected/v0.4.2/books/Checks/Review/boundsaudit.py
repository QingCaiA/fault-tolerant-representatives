"""Derive margin bounds independently from color-resolved group masses.
Treat the free parameter in each single-kernel block independently."""
from fractions import Fraction as Q
from math import prod, comb, floor, ceil
from itertools import product
param=[(2,4),(7,3),(7,3)]
local=[]
class Row:
    def __init__(self,r,m,q,cross,color):
        self.q=q
        self.c=cross
        self.z=color
        self.type='Q' if q else ('G' if not cross else 'P' if color else 'D')
        k=1 if cross==0 else (3 if q and cross==1 else 2)
        self.mass=Q(k,3**q)
        a=Q(m-1,r-1)
        self.slope=-a if self.type=='D' else (Q(1) if self.type=='G' else Q())
        self.tau=2*r*a/m if self.type=='G' else Q(1)
        self.limit=(1+a if self.type=='D' else 1+1/a)
for r,m in param:
    local.append([Row(r,m,q,j,z) for q,j,z in product(range(2),range(r+1),range(m+1)) if j+z])
classes={'A':(0,lambda x:x.z==1),'B':(0,lambda x:x.z==0),'C':(1,lambda x:x.c==1),
         'D':(1,lambda x:x.c==2),'E':(1,lambda x:x.c==0),'q1':(0,lambda x:x.q==1),
         'q2':(1,lambda x:x.q==1),'e1':(0,lambda x:x.c==0),'d1':(0,lambda x:x.c==1),
         'd2':(0,lambda x:x.c==2),'C2':(1,lambda x:x.z==1),'N':(1,lambda x:x.z==0)}
def event(rows,i,pred):
    return [x for x in rows[i] if pred(x)]
def moment(rows,read):
    return prod(sum(x.mass*read(x) for x in g) for g in rows)
def raw(rows):
    return moment(rows,lambda x:1)
def weighted(rows):
    return moment(rows,lambda x:x.tau)
def blocks(q):
    vals=[['Q'] if i==q else ['P','GD'] for i in range(3)]
    for types in product(*vals):
        yield [[x for x in g if x.type in t] for g,t in zip(local,types)], [i for i,t in enumerate(types) if t=='GD']
p=Q(comb(29,14)+15*comb(29,13),comb(44,14))
den=sum(raw(rows) for q in range(-1,3) for rows,_ in blocks(q))
L=p*sum(weighted(rows) for q in range(-1,3) for rows,_ in blocks(q))/den
print('den,L=',den,L)
endpoints={}
for name,(i,pred) in classes.items():
    orig=lo=hi=Q()
    for q in range(-1,3):
        for rows,free in blocks(q):
            rows[i]=event(rows,i,pred)
            x=raw(rows)
            orig+=x
            if q==-1:
                value=x-moment(rows,lambda r:r.slope)
                lo+=value
                hi+=value
            elif not free:
                lo+=x
                hi+=x
            elif len(free)==1:
                j=free[0];r,m=param[j];a=Q(m-1,r-1)
                # Endpoints evaluated inside this fixed-index block.
                t=sum(row.mass*row.slope for row in rows[j])
                slope=t*raw([g for k,g in enumerate(rows) if k!=j])
                lo+=x+min(-slope,slope/a)
                hi+=x+max(-slope,slope/a)
            elif i not in free:
                y=weighted(rows)
                lo+=y/prod(max(z.tau for z in local[j]) for j in free)
                hi+=y
            else:
                hi+=sum(z.mass*z.limit for z in rows[i])*weighted([g for k,g in enumerate(rows) if k!=i])
    endpoints[name]=(floor((orig-p*hi)/den*10**10)-1,ceil((orig-p*lo)/den*10**10)+1)
    print(name,*endpoints[name])

assert den==Q(529997,3) and L==Q(45961612655,3627425199596)
assert endpoints==dict(A=(2059908168,2063169693),B=(1644783792,1667462610),
    C=(1432122426,1436569421), D=(1326650185,1330529459),E=(491577305,500149232),
    q1=(1885517202,1889503403),q2=(1661187797,1670129415),e1=(1594450958,1602331295),
    d1=(4307527340,4321793266),d2=(3982438167,3996016817),
    C2=(2512665363,2519829974),N=(2345604755,2360405478))
