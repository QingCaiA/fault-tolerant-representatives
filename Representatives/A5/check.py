"""Exact checks on the recurrence, reflection, interpolation and Boolean readout."""
from fractions import Fraction as F
def check(ok):
    if not ok:
        raise ValueError('identity failed')

L,C=[1,2],[2,2]
for _ in range(120):
    for x in (L,C):
        x.append(2*x[-1]+x[-2])
for n in range(2,101):
    p=F(C[n],8*L[n])
    x=[F(L[i-1]*L[n-i-1],L[n]) for i in range(1,n)]
    for i,y in enumerate(x,1):
        j=min(i,n-i)
        check(y==p+(-1)**(j+1)*F(C[n-2*j],8*L[n]))
    if n<=15:
        z=[F(0)]*n
        for mask in range(1<<(n-1)):
            if mask & (mask<<1):
                continue
            mass=F(1,4**mask.bit_count())
            z[0]+=mass
            for i in range(1,n):
                if mask>>(i-1)&1:
                    z[i]+=mass
        check(z[0]==F(L[n],2**n) and x==[v/z[0] for v in z[1:]])
    for q,d in [(1,6),(2,34)]:
        P=[0,1]
        for _ in range(10):
            P.append(d*P[-1]-P[-2])
        for b in range(1,11):
            for j in range(1,n//2-q*b+1):
                for i in range(b+1):
                    check(P[b]*C[n-2*(j+i*q)]==P[b-i]*C[n-2*j]+P[i]*C[n-2*(j+b*q)])
# A toy character system with label determined by the low three bits.
S={8:1,16:-2,24:5}
def chi(s,x):
    return (-1)**((s&x).bit_count())
weights=[F(16,32)*sum(z*chi(s,x) for s,z in S.items()) for x in range(32)]
for s,z in S.items():
    for sign in (1,-1):
        for mask in range(256):
            xs=[x for x in range(32) if (mask>>(x&7))&1 and chi(s,x)==sign]
            check(sum(weights[x] for x in xs)==sign*mask.bit_count()*z)
            check(len(xs)==2*mask.bit_count())
print("PASS: n=2..100; direct sums to n=15; 1536 Boolean readouts")
