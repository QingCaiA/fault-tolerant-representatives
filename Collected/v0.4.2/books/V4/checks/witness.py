"""DFA filters on the fixed and offset families. Python 3.11+, standard library."""
from dataclasses import dataclass
from math import lcm
from collections import deque

def then(u,v):
    return tuple(v[q] for q in u)

def power(u,n):
    r=tuple(range(len(u)))
    while n:
        if n&1:
            r=then(r,u)
        n//=2
        u=then(u,u)
    return r

def order(c):
    if c==1:
        return 1
    if c<=0 or c%2==0:
        raise ValueError(c)
    t,x=1,2%c
    while x!=1:
        t+=1
        x=2*x%c
    return t

def cycles(z):
    seen=set()
    for q in range(len(z)):
        path={}
        while q not in seen:
            seen.add(q)
            path[q]=len(path)
            q=z[q]
        if q in path:
            yield len(path)-path[q]

@dataclass(frozen=True)
class DFA:
    z: tuple
    o: tuple
    start: int
    finals: frozenset
    def __post_init__(self):
        s=len(self.z)
        if len(self.o)!=s or any(not 0<=i<s for i in (*self.z,*self.o,self.start,*self.finals)):
            raise ValueError("not a total binary DFA")
    def read(self,w):
        x=self.start
        for c in w:
            x=(self.o if c=='1' else self.z)[x]
        return x in self.finals

def levels(z,a=(0,)):
    lens=list(cycles(z))
    L=lcm(*lens)
    P=lcm(*(order(c//(c&-c)) for c in lens))
    t=len(a)
    # A full offset period acts as m -> 2**t*m + C. Its translation
    # need not disappear after P steps; see the report for the correction.
    odd=L//(L&-L)
    C=0
    for v in a:
        C=(2*C+v)%odd
    from math import gcd
    h=P//gcd(t,P)
    # Sum 1+u+...+u^(h-1) via affine exponentiation.
    u,v=pow(2,t,odd),C
    shift=0
    i=h
    while i:
        if i%2:
            shift=(u*shift+v)%odd
        v,u=(u*v+v)%odd,u*u%odd
        i//=2
    ph=t*h*(odd//gcd(odd,shift))
    b=len(z).bit_length()+1
    return L,P,b,ph

def solve(A,a=(0,),d=0,x=None):
    """First r, or None with a closed set. x is the first marker from the right."""
    if x is None:
        x=d+2
    if not a or min(a)<0 or d<0 or x<d+2:
        raise ValueError("offset parameters")
    z,o,q,F=A.z,A.o,A.start,A.finals
    n=len(z)
    L,P,b,T=levels(z,a)
    def small(m):
        return m if m<n else n+(m-n)%L
    f=then(o,power(z,small(x-1)))
    m=x
    for j in range(1,b):
        if f[q] in F:
            return j,None
        v=a[(j-1)%len(a)]
        f=then(then(o,power(z,small(m+v-1))),f)
        m=2*m+v
    H=tuple(range(n))
    first={}
    # m-1 >= n. From here on only the residue is needed.
    # All zero runs now reach a cycle. Keep only small residues per cycle.
    start_on_cycle=power(z,n)
    rings={}
    for i in set(start_on_cycle):
        if i in rings:
            continue
        ring=[i]
        while z[ring[-1]]!=i:
            ring.append(z[ring[-1]])
        for ix,j in enumerate(ring):
            rings[j]=(ring,ix,len(ring))
    routes=[rings[start_on_cycle[j]] for j in o]
    rem={c:m%c for _,_,c in routes}
    for t in range(T):
        first.setdefault(H[q],t)
        v=a[(b-1+t)%len(a)]
        shift={c:(j+v-1-n)%c for c,j in rem.items()}
        H=tuple(H[ring[(ix+shift[c])%c]] for ring,ix,c in routes)
        rem={c:(2*j+v)%c for c,j in rem.items()}
    pred=[[] for _ in z]
    for i,y in enumerate(H):
        pred[y].append(i)
    dist={i:0 for i in range(n) if f[i] in F}
    todo=deque(dist)
    while todo:
        i=todo.popleft()
        for y in pred[i]:
            if y not in dist:
                dist[y]=dist[i]+1
                todo.append(y)
    ans=min((b+t+T*dist[y] for y,t in first.items() if y in dist),default=None)
    if ans is not None:
        return ans,None
    C=set(first)
    todo=deque(C)
    while todo:
        i=H[todo.popleft()]
        if i not in C:
            C.add(i)
            todo.append(i)
    if any(f[i] in F for i in C) or not all(H[i] in C for i in C):
        raise ArithmeticError("closure")
    return None,frozenset(C)

def unrestricted(A):
    """All nonempty w ending in zero. Returns (length, leading zeros, x, r)."""
    s=len(A.z)
    L,_,_,_=levels(A.z)
    best=None
    q=A.start
    for y in range(1,s+1):
        q=A.z[q]
        if q in A.finals:
            best=(y,y,0,0)
            break
    q=A.start
    for y in range(s):
        B=DFA(A.z,A.o,q,A.finals)
        for x in range(2,s+L+1):
            r,_=solve(B,x=x)
            if r is not None:
                z=(y+(x<<(r-1)),y,x,r)
                if best is None or z<best:
                    best=z
        q=A.z[q]
    return best

def filter_for(moduli,target):
    """r >= h+1 and r == target modulo the joint period."""
    if not moduli or any(c<3 or c%2==0 for c in moduli):
        raise ValueError("use odd cycle lengths >=3")
    # states 0,1,2 = start, reject, accept
    z=[1,1,2]
    o=[3,1,2]
    for i,c in enumerate(moduli,1):
        u=len(z)
        test=pow(2,(target-i)%order(c),c)-1
        for j in range(c):
            z.append(u+(j+1)%c)
            o.append((u+c if i<len(moduli) else 2) if j==test else 1)
    return DFA(tuple(z),tuple(o),0,frozenset([2]))

def word(r,a=(0,),d=0,x=None):
    if x is None:
        x=d+2
    if r<1:
        raise ValueError(r)
    w="1"+"0"*(x-1)
    for i in range(r-1):
        w="1"+"0"*(len(w)+a[i%len(a)]-1)+w
    return w

def key(z,d,a):
    m=len(z)
    if m<2 or not z.endswith('0'):
        raise ValueError(z)
    if z[0]=='0':
        return "0"*(m-d) if m>=d+2 else "01"+"0"*(m-2)
    j=z.count('1')-1
    return "0"*(max(1,z.find('1',1)-d-a[(j-1)%len(a)]) if j else 1)

def product(x,y,d=0,a=(0,)):
    if x.startswith('0') and not y:
        return '0'
    if y.startswith('1') and '1' in y[1:]:
        z=y[1:y.rindex('1')]
        if x=='0'+z or (x.startswith('10') and (len(z)<2 or not z.endswith('0'))):
            return z
    if x.startswith('0') and y.startswith('0') and len(x)>=2 and x.endswith('0'):
        hits=[c+x[1:] for c in '01' if key(c+x[1:],d,a)==y]
        if len(hits)>1:
            raise ArithmeticError("two owners")
        if hits:
            return hits[0]
    return (x if len(x)>=len(y) else y)+'1'

def inspect(w,d=0,a=(0,)):
    """Recompute every forced original edge, using sets of integer cells for intervals."""
    if not w.endswith("0"):
        raise ValueError(w)
    edges=[('0'+w,'','0')]
    cells=set()
    disjoint=True
    for i in range(len(w)-1):
        z=w[i:]
        y=key(z,d,a)
        edges.append(('0'+z[1:],y,z))
        add=set(range(len(y)+d,len(z)))
        if cells & add:
            disjoint=False
        cells.update(add)
    if not all(product(x,y,d,a)==z for x,y,z in edges):
        raise ArithmeticError("not an edge")
    if not all(len({e[j] for e in edges})==len(w) for j in [0,2]):
        raise ArithmeticError("left/output clash")
    return disjoint and len(set(e[1] for e in edges))==len(w),edges
