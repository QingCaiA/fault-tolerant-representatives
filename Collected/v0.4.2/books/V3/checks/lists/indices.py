"""Section 7: consecutive indices of occupancies. Standard library, no large powers."""
from itertools import product
from math import prod, factorial

def width(N):
    if N<2: raise ValueError("At least two distinct occupancies required.")
    return 2 + N*(N-1).bit_length()

class Index:
    """A local occupancy is a nonnegative integer mask. Class 0 has no q."""
    def __init__(self,ordinary,owners,tail):
        self.orders=tuple(tuple(sorted(set(a))) for a in (ordinary,owners,tail))
        if any(not a for a in self.orders): raise ValueError("Empty local class")
        self.maps=tuple({x:i for i,x in enumerate(a)} for a in self.orders)
        if set(self.maps[0]) & set(self.maps[1]): raise ValueError("Ordinary/owner overlap")
        self.offsets=[0]
        self.shapes=[]
        for owner in range(4):
            axes=tuple(int(owner==j) for j in range(1,4))+(2,)
            self.shapes.append(axes)
            self.offsets.append(self.offsets[-1]+prod(len(self.orders[a]) for a in axes))
        self.N=self.offsets[-1]
        self.bits=width(self.N)
    def rank(self,key):
        if len(key)!=4: raise ValueError("Four blocks required")
        owners=[j for j,x in enumerate(key[:3],1) if x in self.maps[1]]
        if len(owners)>1: raise ValueError("Shared name repeated")
        c=owners[0] if owners else 0
        r=0
        for a,x in zip(self.shapes[c],key):
            r=r*len(self.orders[a])+self.maps[a][x]
        return 1+self.offsets[c]+r
    def unrank(self,i):
        if not 1<=i<=self.N: raise ValueError("Index out of range")
        c=next(j for j in range(4) if i<=self.offsets[j+1])
        r=i-1-self.offsets[c]
        out=[]
        for a in reversed(self.shapes[c]):
            r,p=divmod(r,len(self.orders[a]))
            out.append(self.orders[a][p])
        assert r==0
        return tuple(reversed(out))

def check():
    if not __debug__: raise RuntimeError('Enable assertions')
    # Enumerate the mixed radix convention completely on small artificial axes.
    total=0
    for v,t,z in product(range(1,5),range(1,4),range(1,4)):
        o=tuple(range(v));q=tuple(range(100,100+t));f=tuple(range(z))
        idx=Index(o,q,f)
        j=0
        for axes in ((o,o,o,f),(q,o,o,f),(o,q,o,f),(o,o,q,f)):
            for xs in product(*axes):
                j+=1
                assert idx.rank(xs)==j and idx.unrank(j)==xs
        assert j==z*(v**3+3*t*v**2)==idx.N
        total+=j
    # Check local lists from scratch (all legal assignments within a block).
    cases=[]
    for m in (3,4,5,8):
        A=range(3);B=range(3,6);C=range(6,6+m);e=m+6;q=e+1
        def masks(axes):
            return {sum(1<<x for x in r) for r in product(*axes) if len(set(r))==len(r)}
        x=masks((A,B,list(C)+[e],list(A)+list(B)+[e,q]))
        y=masks((A,range(7),range(7)))
        i=Index([a for a in x if not (a>>q)&1],[a for a in x if (a>>q)&1],y)
        v=27*m+18;t=9*(m+1)
        assert tuple(map(len,i.orders))==(v,t,31)
        assert i.N==31*(v**3+3*t*v**2)
        assert i.N>=13122*(m-1)**3
        # Class boundaries, changes of each local digit, and a deterministic sample.
        probes={1,i.N}
        for a,b,axes in zip(i.offsets,i.offsets[1:],i.shapes):
            assert b-a==prod(len(i.orders[h]) for h in axes)
            probes.update([a+1,b])
            for k,h in enumerate(axes):
                scale=prod(len(i.orders[j]) for j in axes[k+1:])
                for r in range(len(i.orders[h])):
                    probes.update([a+1+r*scale,a+(r+1)*scale])
        probes.update(1+((t0*10000019+19)%i.N) for t0 in range(2000))
        assert all(i.rank(i.unrank(j))==j for j in probes)
        assert i.bits==2+i.N*(i.N-1).bit_length()
        cases.append((m,i.N,len(probes),i.N*i.bits+1))
    # Exact boundary of the base comparison for a range of small N.
    for N in range(2,80):
        b=1<<width(N)
        assert b>=4*N**N and factorial(N)<b-1
        lower=factorial(N)*sum(b**j for j in range(1,N))
        assert lower<b**N
        assert (b**N).bit_length()==width(N)*N+1
    print("Section 7: contiguous small-axis indices",total)
    print("Section 7: (m, N, checked indices, max bits per power)",cases)
if __name__=='__main__':check()
