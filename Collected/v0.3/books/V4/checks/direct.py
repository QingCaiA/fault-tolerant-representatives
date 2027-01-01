"""Stateless three-column reader for the fixed binary operation. Python 3.11+.
Columns 0,1,2 are left, right and product. All outputs are literal words.
Python object overhead is not part of the packed RAM bounds in the report.
"""
from dataclasses import dataclass
from collections import deque


def binary(w):
    return isinstance(w, str) and not (set(w) - {'0', '1'})


def critical(z):
    return len(z) >= 2 and z.endswith("0")


def key(z):
    if not critical(z):
        raise ValueError("noncritical")
    return '0' * (len(z) if z[0] == '0' else max(1, z.find('1', 1)))


def product(x, y):
    if x.startswith("0") and not y:
        return "0"
    if y.startswith('1') and y.count('1') >= 2:
        z = y[1:y.rfind('1')]
        if x == '0'+z or (x.startswith('10') and not critical(z)):
            return z
    if x.startswith('0') and y.startswith('0'):
        for c in '01':
            z = c+x[1:]
            if critical(z) and key(z) == y:
                return z
    return (x if len(x) >= len(y) else y)+'1'


def offer(c, w, alpha, beta, j):
    if c == 0:
        return w, alpha+w, alpha+w+'1'
    if c == 1:
        return beta+w, w, beta+w+'1'
    return '0'+w, '1'+w+'1'+'0'*j, w


class Direct:
    """Subclasses implement lookup(c,w,emit), returning None on a miss.
    A hit returns the old edge if emit, otherwise True, without expansion.
    All old points have parent depth at most one in the two applications.
    """
    alpha, beta, j = '01', '11', 0

    def parent(self, c, w, i, k):
        a,b = self.alpha, self.beta
        if c == 0:
            if w.startswith('0', i, k):
                return 2, i+1, k
            if w.startswith(b, i, k):
                return 1, i+len(b), k
        elif c == 1:
            if w.startswith(a, i, k):
                return 0, i+len(a), k
            if k-i >= self.j+2 and w[i] == '1' and w[k-self.j-1] == '1' and (
                    not self.j or w.count('1', k-self.j, k) == 0):
                return 2, i+1, k-self.j-1
        elif k > i and w[k-1] == '1':
            if w.startswith(a, i, k-1):
                return 0, i+len(a), k-1
            if w.startswith(b, i, k-1):
                return 1, i+len(b), k-1

    def read(self, col, word):
        if col not in (0,1,2) or not binary(word):
            raise ValueError("invalid point")
        at = col, 0, len(word)
        prev = first = None
        depth = 0
        while True:
            p = self.parent(at[0], word, at[1], at[2])
            if p is None:
                break
            if depth == 0:
                first = p
            prev, at = at, p
            depth += 1
        def fetch(point, emit):
            c,i,k = point
            return self.lookup(c,word[i:k],emit)
        root = fetch(at, depth == 0)
        if root is not None and not depth:
            return root
        # At the root the offer is active iff the root is not old.
        active = root is None
        if depth and not active:
            nxt = fetch(prev, depth == 1)
            if nxt is not None and depth == 1:
                return nxt
            active = nxt is None
            depth -= 1
        if depth % 2:
            active = not active
        if active:
            return offer(col, word, self.alpha, self.beta, self.j)
        c,i,k = first
        return offer(c, word[i:k], self.alpha, self.beta, self.j)


class Impossible(ValueError):
    pass


class Finite(Direct):
    """Normalize any finite list of specified triples, then choose safe codes."""
    def __init__(self, given):
        self.table = [{}, {}, {}]
        self.edges = []
        for row in given:
            self.add(tuple(row))
        # Each critical extension removes one letter of the unpaid owner's word.
        # Free repairs use the first still unused left word from a disjoint pool.
        spare = 0
        for x,_,_ in self.edges:
            if not x.startswith('0') or x[1:] in self.table[2]:
                continue
            z = x[1:]
            if critical(z):
                self.add(('0'+z[1:], key(z), z))
            else:
                while True:
                    u = '10'+bin(spare+1)[3:]
                    spare += 1
                    if u not in self.table[0]:
                        break
                j = 0
                while '1'+z+'1'+'0'*j in self.table[1]:
                    j += 1
                self.add((u,'1'+z+'1'+'0'*j,z))
        size = len(self.edges)
        d = (2*size).bit_length()
        def missing(prefix, c):
            occupied = {v[:2+d] for r in (c,2) for v in self.table[r] if len(v)>=2+d}
            for i in range(2*size+1):
                test = prefix+(format(i,'0'+str(d)+'b') if d else '')
                if test not in occupied:
                    return test
            raise AssertionError("missing prefix")
        self.alpha, self.beta = missing('01',1), missing('11',0)
        used = {len(v)-1-v.rfind("1") for v in self.table[1]
                if v.startswith('1') and v.count('1')>=2}
        self.j = next(i for i in range(size+1) if i not in used)

    def add(self,e):
        if len(e)!=3 or not all(map(binary,e)) or product(*e[:2])!=e[2]:
            raise Impossible(("not an edge", e))
        if self.table[0].get(e[0]) == e:
            return
        for c,p in enumerate(e):
            if p in self.table[c]:
                raise Impossible(("collision", c, self.table[c][p], e))
        for c,p in enumerate(e):
            self.table[c][p] = e
        self.edges.append(e)

    def lookup(self,c,w,emit):
        return self.table[c].get(w)


@dataclass(frozen=True)
class Shape(Direct):
    # n = total length. a and h are least and largest marked positions.
    # a=h=0 is all zeros. Use doubling(r) for the very large compressed case.
    n:int
    a:int=0
    h:int=0

    def __post_init__(self):
        if self.n < 1 or (self.a,self.h)!=(0,0) and not (
                2 <= self.a <= self.h <= self.n and self.h%self.a == 0
                and (self.h//self.a).bit_count()==1):
            raise ValueError("bad parameters")

    @classmethod
    def parse(cls,w):
        if not binary(w) or not w.endswith('0'):
            raise Impossible("word must end in zero")
        a = h = 0
        for i,c in enumerate(reversed(w),1):
            if c == '1':
                if h and i != 2*h:
                    raise Impossible(("non-doubling", h,i))
                if not a:
                    a = i
                h = i
        return cls(len(w),a,h)

    def marked(self,m):
        return bool(self.a and self.a <= m <= self.h and m%self.a==0
                    and (m//self.a).bit_count()==1)

    def suffix(self,m):
        if not 1<=m<=self.n:
            raise ValueError("bad suffix length")
        data = bytearray(b'0')*m
        i = self.a
        while i and i<=min(m,self.h):
            data[-i] = 49
            i *= 2
        return data.decode()

    def seed(self):
        return '0'+self.suffix(self.n), '', '0'

    def force(self,m):
        if not 2<=m<=self.n:
            raise ValueError("bad target length")
        k = 1 if m==self.a else (m//2 if self.marked(m) else m)
        z = self.suffix(m)
        return '0'+z[1:], '0'*k, z

    def lookup(self,c,w,emit):
        if c==1:
            k = len(w)
            if k>self.n or k==(self.h or 1) or '1' in w:
                return None
            if not emit:
                return True
            if k==0:
                return self.seed()
            return self.force(self.a if k==1 else (2*k if self.marked(k) else k))
        if c==0:
            if not w.startswith('0'):
                return None
            w = w[1:]
        m = len(w)
        if not 1<=m<=self.n or self.suffix(m)!=w:
            return None
        if not emit:
            return True
        if (c==0 and m==self.n) or (c==2 and m==1):
            return self.seed()
        return self.force(m+(c==0))


class Power(Direct):
    """Only r is stored. Use the bounded-length branch before building 2**r."""
    def __init__(self,r):
        if not isinstance(r,int) or r<1:
            raise ValueError("positive exponent required")
        self.r=r

    def lookup(self,c,w,emit):
        # If N exceeds 2*(len(w)+2), replace it locally by a still larger
        # than necessary power of two. No short lookup below can see the cut.
        if emit and ((c==1 and not w) or (c==2 and w=='0')):
            return self.seed()
        m = min(self.r, (len(w)+2).bit_length()+1)
        return Shape(1<<m,2,1<<m).lookup(c,w,emit)

    def seed(self):
        n=1<<self.r
        return Shape(n,2,n).seed()


def decide(zero, one, start, accept, restricted=False):
    """DFA filter on the left payload w. Positive answer (a,r,pad).
    (0,0,pad) means all zeros. No word expansion. None certifies emptiness
    by exhaustion of the finite graph proved in the report.
    """
    z,b = tuple(zero),tuple(one)
    s = len(z)
    final=set(accept)
    if len(b)!=s or any(i not in range(s) for i in (*z,*b,start,*final)):
        raise ValueError("DFA")
    if not restricted:
        q=start
        for pad in range(1,s+1):
            q=z[q]
            if q in final:
                return (0,0,pad)
    pre={}
    q=start
    for i in range(1 if restricted else s):
        pre.setdefault(q,i)
        q=z[q]
    # g_i = transformation of 0^i (i starts at 1)
    orbit,where=[],{}
    g=z
    while g not in where:
        where[g]=len(orbit)
        orbit.append(g)
        g=tuple(z[q] for q in g)
    mu=where[g]
    L=len(orbit)
    def sub(i):
        return i if i<L else mu+(i-mu)%(L-mu)
    incoming=[[] for _ in range(s*L)]
    queue=deque()
    seen={}
    for i,g in enumerate(orbit):
        j=sub(2*i+2)
        for p in range(s):
            q=g[b[p]]
            incoming[i*s+q].append(j*s+p)
            if q in final and (not restricted or i==0):
                seen[i*s+p]=(i+2,1)
                queue.append(i*s+p)
    while queue:
        node=queue.popleft()
        a,r=seen[node]
        if node%s in pre:
            return a,r,pre[node%s]
        for v in incoming[node]:
            if v not in seen:
                seen[v]=(a,r+1)
                queue.append(v)
    return None


def expand(a,r,pad):
    """Materialize only on explicit request."""
    if not a:
        return Shape(pad)
    h=a<<(r-1)
    return Shape(h+pad,a,h)
