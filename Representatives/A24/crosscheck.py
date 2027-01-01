"""Independent verification of the seven-vertex certificate.
Enumerate ideals by faces, optimize doubled assignments in another order, and
cover all ordered pairs of labelled special tables by bit sets. No dominance
pruning, orbit representatives, third party packages, or certificate input.
"""
from itertools import combinations, product
from functools import lru_cache
from collections import Counter
if not __debug__: raise RuntimeError('assertions required')

def rows():
    # 16 slots. A 4-face would use all slots and leave missing singleton faces.
    V=range(6)
    pairs=list(combinations(V,2))
    triples=list(combinations(V,3))
    for m in range(10):
        for edges in combinations(pairs,m):
            available=[t for t in triples if all(p in edges for p in combinations(t,2))]
            for high in combinations(available,9-m):
                yield [()]+[(j,) for j in V]+list(edges)+list(high)

U=[[],[],[],[],[]]
for d in range(17):
    for c in range(max(1,d),17):
        for b in range(max(1,d),17):
            a=32-b-c-d
            if max(b,c)<=a<=16:
                v=(a,b,c,d)
                U[2].append(v)
                if sum(max(0,z-8) for z in v)<=5: U[1].append(v)
                if c+d<=5:
                    U[0].append(v)
                    if c+d>=3:U[3].append(v)
                    if c+d>=2:U[4].append(v)

# Little-endian integer packing. In the central digit the product computes
# the dot product of 16 coefficients. Every digit is below 2^24.
def pack(x):return sum(v<<(24*i) for i,v in enumerate(x))
def vals(r):
    return [min(r[u],r[v]) for u in range(4) for v in range(4)]
words=[[pack(vals(v)[::-1]) for v in choices] for choices in U]
@lru_cache(None)
def cost(p,i,j):
    def restricted(k,s):
        if k!=0 or s>2:return k
        return 3 if s==1 else 4
    i=restricted(i,p[2]+p[3])
    j=restricted(j,p[1]+p[3])
    if len(U[i])>len(U[j]):
        p=(p[0],p[2],p[1],p[3])
        i,j=j,i
    best=0
    for t in U[i]:
        # Fix edge copies (b,c) at second unit vertex; sum out the two
        # values of the edge between the first unit vertex and special.
        v=[]
        for x,y in product(range(4),repeat=2):
            v.append(sum(min(p[2*a+x//2],p[2*r+y//2])*min(t[2*a+x%2],t[2*r+y%2])
                         for a,r in product(range(2),repeat=2)))
        z=pack(v)
        best=max(best,max(((z*w)>>360)&16777215 for w in words[j]))
    return best

def main():
    # Bit 0 is now the special-special edge.
    P=list(combinations(range(1,6),2))
    def proj(t,e):
        r=Counter(2*int(e[0] in f)+int(e[1] in f) for f in t)
        return tuple(r[j] for j in range(4))
    L=list(rows())
    assert len(L)==len({tuple(t) for t in L})==25855
    profiles=[tuple(proj(t,e) for e in P) for t in L]
    print("specials",len(L),"unit profiles",list(map(len,U)),flush=True)
    for a in range(3):
        A=set(range(1,1+a))
        B=set(range(1,5))-A
        def bounds(T):
            def tag(x):return 2 if x==5 else int(x not in T)
            def eff(r,e):
                base=100*cost(r,tag(e[0]),tag(e[1]))
                flag=(len(T)==2 and set(e)==T and any(x%2 for x in r))
                return base//100,flag
            return [tuple(eff(r,e) for r,e in zip(row,P)) for row in profiles]
        X,Y=bounds(A),bounds(B)
        # For fixed charged triangles, mark all rows of Y certified at once.
        buckets=[]
        for j in range(10):
            pos={}
            for n,w in enumerate(Y):
                p=w[j]
                pos[p]=pos.get(p,0)|(1<<n)
            buckets.append(pos)
        disj=[(i,j) for i,e in enumerate(P) for j,f in enumerate(P) if set(e).isdisjoint(f)]
        assert len(disj)==30
        def passes(limit):
            @lru_cache(None)
            def cover(j,x,b):
                good=0
                for (y,c),bits in buckets[j].items():
                    if (97 if b and c else 100)*x*y<=limit:
                        good|=bits
                return good
            full=(1<<len(Y))-1
            for v in X:
                m=0
                for i,j in disj:
                    m|=cover(j,*v[i])
                    if m==full:break
                if m!=full:return False
            return True
        w=[13385779200,12806144000,14192381952][a]
        assert passes(w) and not passes(w-1)
        assert 2048*w < 1089*100*16384**2
        print("a",a,"ordered pairs",len(X)*len(Y),"sharp numerator for this test",w,flush=True)
    print("PASS")
if __name__=='__main__':main()
