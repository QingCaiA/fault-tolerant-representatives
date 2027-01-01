"""Exact finite checks. All field operations below are for prime fields."""
from itertools import product, combinations
from fractions import Fraction as F
from collections import Counter
def check(ok):
    if not ok:
        raise ValueError("identity failed")
for q in [3,5,7,11,13]:
    nu=next(i for i in range(1,q) if i not in {x*x%q for x in range(q)})
    cols=list(product([1,nu],range(q)))
    G=[[(s*y-s*s*pow(4*d,-1,q))%q for d,y in cols] for s in range(q)]
    G+=[[(d*(y+t)**2)%q for d,y in cols] for t in range(q)]
    for a,b in combinations(G,2):
        check(Counter((i-j)%q for i,j in zip(a,b))==Counter({i:2 for i in range(q)}))
    # a=d=b=1, r=2. All labels i,v, one direction.
    if q>5:
        continue
    labels=list(product(range(2*q), range(q)))
    Y=[]
    for j in range(2*q):
        Y.append((F(q-1,2*q*q),[(G[i][j]+v)%q for i,v in labels]))
    for u,w in product(range(q),repeat=2):
        Y.append((F(1,q**3),[(1+i%q*u+i//q*w)%q for i,v in labels]))
    counts=Counter()
    for mass,seq in Y:
        for x in range(q):
            counts[frozenset(i for i,j in enumerate(seq) if j==x)]+=mass/q
    check(sum(counts.values())==1 and counts[frozenset()]>0)
    for size in [1,2]:
        for subset in combinations(range(len(labels)),size):
            check(sum(a for s,a in counts.items() if s.issuperset(subset))==F(1,q**size))
    n=len(labels)
    p=F(1,q)
    z=p/(n+2)
    T,a,b=z*(1-z),p*z*(p-z),p*(1-p)
    eps=counts[frozenset()]/(T*counts[frozenset()]+a+b)
    for i in range(3):
        check(T*p**i==b*z**i+a-(i==0)*(a+b-T))
    check((1-eps*T)*counts[frozenset()]-eps*(a+b-T)==eps*T>0)
    print(q,n,len(counts))
print("PASS: difference matrices for five primes; moments and filling for q=3,5")
