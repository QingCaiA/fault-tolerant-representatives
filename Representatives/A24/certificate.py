"""Integer-only certificates for row projections. Python 3.10+, no input files."""
from itertools import combinations, combinations_with_replacement, product
from functools import lru_cache
from fractions import Fraction as Q

if not __debug__:
    raise RuntimeError("Do not disable assertions")

def boxes():
    # k unrestricted three-choice links, no fixed link. Product test at k=3.
    b = [sum(1 << j for j in range(16) if (i ^ j) < 8 and not i & j & 7)
         for i in range(16)]
    top = max(sum(sorted(((mask & v).bit_count() for v in b), reverse=True)[:8])
              for s in combinations(range(16), 8) for mask in [sum(1 << i for i in s)])
    assert top == 27
    print("3 links: 12870 row sets, disjoint pairs max", top)
    for k in range(1,8):
        n = 2**k
        w = sorted([2**(k-i.bit_count()) for i in range(n)], reverse=True)
        p = [sum(w[:i]) for i in range(n+1)]
        assert p[-1] == 3**k
        v = max(p[i]**2 + p[n-i]**2 for i in range(n//2+1))
        print("k", k, "two-slice L2 numerator", v, "sum numerator", 2*p[n//2])
        if k >= 4:
            assert 2*3**k * v**2 <= 4**k * 9**(2*k)
        if 2 <= k <= 4:
            assert 3**k * (2*p[n//2])**2 <= 4**k * 9**k
    # If p >= 1/10 and k=1,2, the 0-branch holes have mass >= L.
    for k in (1,2):
        vertices = (Q(1,5),Q(1,2)) if k==1 else (Q(1,5),Q(1,4),Q(1,2))
        def L(d):
            return 2*d/3 if k==1 else max(4*d,8*d-1)/9
        T=Q(3,4)**k
        mx=max((1-L(d))*(1-L(e))+d*e/T for d,e in product(vertices,repeat=2))
        assert 2*T*mx**2 <= 1
        print("wide k",k,"corner max", mx)
    # For s=sqrt(p)<=19/60, compare E<=1+g*s with the affine line.
    # g <= sqrt(5/T)-sqrt(10), tested without square roots.
    for f,k in [(0,j) for j in range(5)]+[(1,1),(1,2)]:
        T=Q(3,4)**k/2**f
        l=Q(2,3)**k
        g= (Q(19,60)*(l*l+1/T)-2*l if f==0 else Q(19,60)*(1/T-2*l))
        assert g > -3 and 5/T-10-g*g >= (2*g*Q(3163 if g>=0 else 3162,1000))
        print("narrow f,k",f,k,"slope upper",g)
    assert 3162**2 < 10**7 < 3163**2
    assert Q(19,60)**2 >= Q(1,10)
    assert Q(19,60)*4 + Q(3163,1000) < Q(4472,1000)
    assert Q(4472,1000)**2 < 20
    assert Q(19,60)*(1000+3163) < 2236 and 2236**2 < 5*10**6
    A=Q(16,25)
    assert (1+ A/3 * (2*(1-(1-A)*Q(2,3))-1))**2 < Q(4,3)
    for k in (0,1,2):
        assert 2*Q(3,4)**k/4 * (1+(1-(1-A)*Q(2,3)**k)**2)**2 <= 1
    assert (1-Q(21,64))**6 * 8 <= 1

def ideals(d, cap):
    # Including all lower ideals of size <= cap, by the last bit.
    lev = {0:[0],1:[1]}
    for j in range(d):
        nxt={}
        for a,F in lev.items():
            for b,G in lev.items():
                if b<=a and a+b<=cap:
                    nxt.setdefault(a+b,[]).extend(x | (y<<(2**j)) for x in F
                                                  for y in G if not y & ~x)
        lev=nxt
    for x in lev[cap]:
        if all(x>>2**i&1 for i in range(d)):
            yield tuple(b for b in range(2**d) if x>>b&1)

def six():
    def trace(t,u):
        rows=[sum(1<<(b^i) for b in t if b&u==i) for i in range(32) if not i&~u]
        return sum((x&y).bit_count()**2 for x in rows for y in rows)
    for m in (8,16):
        X=list(ideals(5,m))
        if m==8:
            assert all(sorted(sum(w>>i&1 for w in t) for i in range(5))
                       in ([1,1,2,2,3],[1,2,2,2,2]) for t in X)
        else:
            assert all(sum(sum(w>>i&1 for w in t)<3 for i in range(5))<=1 for t in X)
        r=max(trace(t,3)+trace(t,12) for t in X)
        print("six m",m,"tables",len(X),"trace sum max",r)
        assert 256*r <= 460*m*m
    assert Q(3,4)**2 * Q(460,512) < Q(1089,2048)
    assert Q(25,32)**4 * Q(460,512)*Q(96,128) < Q(1089,2048)**2

# In a triangle, a profile is indexed by two internal bits in the order
# 00,01,10,11. H and L denote a large influence on the present and other
# special vertex respectively. N is the one unit row without a restriction.
def units():
    N=[p for p in product(range(17),repeat=4) if sum(p)==32
       for a,b,c,d in [p] if a>=max(b,c) and min(b,c)>=d and min(b,c)>0]
    H=[p for p in N if p[2]+p[3]<=5]
    L=[p for p in N if sum(min(x,8) for x in p)>=27]
    assert list(map(len,(H,L,N)))==[27,60,325]
    return H,L,N

def matrix(p):
    return tuple(tuple(min(p[2*(i//2)+j//2],p[2*(i%2)+j%2])
                       for j in range(4)) for i in range(4))

def contract(A,B):
    return tuple(sum(x*y for x,y in zip(row,col)) for row in A for col in B)

def dominant(X):
    # Retain all componentwise maximal vectors; each deletion has a dominator.
    keep=[]
    for x in sorted(set(X),key=sum,reverse=True):
        if not any(all(a<=b for a,b in zip(x,y)) for y in keep):
            keep.append(x)
    return keep

@lru_cache(None)
def kernels(i,j):
    H,L,N=units()
    classes=[H,L,N,[p for p in H if p[2]+p[3]>=3],[p for p in H if p[2]+p[3]>=2]]
    F=list(map(matrix,classes[i]))
    G=list(map(matrix,classes[j]))
    return dominant(contract(x,y) for x in F for y in G)

@lru_cache(None)
def triangle(i,j,p):
    if i>j:
        return triangle(j,i,(p[0],p[2],p[1],p[3]))
    # For an H leaf with count 1 or 2 at the special, use the small-branch lemma.
    def restrict(i,f):
        return (3 if f==1 else 4) if i==0 and f<=2 else i
    i,j=restrict(i,p[2]+p[3]),restrict(j,p[1]+p[3])
    if i>j:
        i,j,p=j,i,(p[0],p[2],p[1],p[3])
    coeff=sum(matrix(p),())
    return max(sum(x*y for x,y in zip(coeff,k)) for k in kernels(i,j))

EDGES=list(combinations(range(5),2))
DISJOINT=[(i,j) for i,x in enumerate(EDGES) for j,y in enumerate(EDGES) if not set(x)&set(y)]

def profile(t,i,j):
    a=[0]*4
    for b in t:
        a[2*((b>>i)&1)+((b>>j)&1)]+=1
    return tuple(a)

def seven():
    # All labelled tables, no symmetries needed. Bit 5 joins the two specials.
    P=[tuple(profile(t,i,j) for i,j in EDGES) for t in ideals(6,16)]
    assert len(P)==25855
    print("seven specials",len(P),"triangle unit profiles",list(map(len,units())),flush=True)
    trace=max(sum(min(i,j)**2 for i in v for j in v)
              for v in combinations_with_replacement(range(9),8)
              if sum(v)==32 and len(set(v)-{0})>1)
    assert 10000*trace < 97**2 * 32**2
    print("nonrectangle trace",trace)
    def frontier(L):
        def vector(r):
            v=tuple(triangle(L[i],L[j],p) for (i,j),p in zip(EDGES,r))
            if L.count(0)!=2: return v+(1,)
            h=EDGES.index(tuple(i for i in range(5) if L[i]==0))
            return v+(int(all(z%2==0 for z in r[h])),)
        return dominant(vector(r) for r in P)
    for a in range(3):
        L=[0]*a+[1]*(4-a)+[2]
        X=frontier(L)
        Y=frontier([1-i for i in L[:4]]+[2])
        worst=max(min(x[i]*y[j]*(97 if not (x[-1] or y[-1]) and i==0 and j==7 else 100)
                    for i,j in DISJOINT) for x in X for y in Y)
        print("seven a",a,"frontiers",len(X),len(Y),"max numerator",worst,
              "over",100*16384**2,flush=True)
        assert 2048*worst < 1089*100*16384**2
    print("restricted HH",triangle(0,0,(13,2,1,0)))
    assert 2**16+2*2**10==33*2**11

if __name__=="__main__":
    boxes()
    six()
    seven()
    print("PASS")
