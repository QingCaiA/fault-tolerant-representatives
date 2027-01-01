"""Exact rational polynomial check and exact residual matching sizes."""
from fractions import Fraction as F
from math import comb
from collections import Counter

def verify(test):
    if not test:
        raise ValueError('check failed')

power = [16,-32,F(3328,125),-F(1494,125),F(172474,46875),
         -F(48223,46875),F(6289657,35156250),0,-F(47458321,46875000000)]
lo,hi = F(20,11),F(20,9)
def polynomial(d):
    m = F(83,250)*d*d
    xm = 4*m-4*(d-1)
    return xm*(m*(m-d)+xm) - m**4/12 - m*m*(m-xm)/3 - m**3/9

# An identity between polynomials of degree at most eight.
for d in range(9):
    verify(polynomial(F(d))==sum(c*d**i for i,c in enumerate(power)))
c = [sum(power[i]*comb(i,j)*lo**(i-j)*(hi-lo)**j for i in range(j,9)) for j in range(9)]
b = [sum(c[j]*comb(i,j)/comb(8,j) for j in range(i+1)) for i in range(9)]
verify(min(b)==F(5323030192,1031549124375)>0)
print('Minimum Bernstein coefficient',min(b))

rows = {0:set(range(12))}
for i in range(3):
    for u in range(1+5*i,6+5*i):
        rows[u]={j for j in range(12) if j//4!=i} | set(range(12+3*i,15+3*i))
cols = {j:{i for i,r in rows.items() if j in r} for j in range(21)}
def residual(x,y):
    paired={}
    def augment(i,seen):
        for j in rows[i]-rows[x]:
            if j in seen:
                continue
            seen.add(j)
            if j not in paired or augment(paired[j],seen):
                paired[j]=i
                return True
        return False
    return sum(augment(i,set()) for i in rows if i not in cols[y])
t=Counter((len(rows[x])+len(cols[y]),residual(x,y)) for x in rows for y in rows[x])
verify(t=={(23,3):12,(22,5):120,(16,10):45})
print('Degree sum, residual matching size -> count',t)
