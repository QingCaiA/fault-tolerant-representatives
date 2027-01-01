"""Independent m=3 rank check for Section 8, using the Gram matrix of the
first twelve boards. No input files. Standard library, Python 3.11+.

The computation does not use the kernel dimensions or the tensor overlap
formula of Proposition 8.3. A modular rank is only a real rank LOWER bound.
The matching upper bounds in the text are needed. Use --plain to repeat
the elimination with ordinary lists instead of packed rows.
"""
from collections import Counter
from itertools import combinations_with_replacement, product
from math import factorial, prod
import struct
import sys

P = 1_000_003
if not __debug__:
    raise RuntimeError("Assertions must be enabled.")


def plain(rows):
    """Ranks of a matrix and of its top left (n-1)-by-(n-1) minor, mod P."""
    basis = {}
    n = len(rows[0])
    for i, row in enumerate(rows):
        if i == len(rows) - 1:
            sub = sum(k < n-1 for k in basis)
        r = [x % P for x in row]
        for j in range(n):
            c = r[j]
            if not c:
                continue
            if j not in basis:
                inv = pow(c, -1, P)
                basis[j] = [x * inv % P for x in r[j:]]
                break
            r[j:] = [(x - c * y) % P for x, y in zip(r[j:], basis[j])]
    return len(basis), sub


def packed(rows):
    """Same elimination using one integer for the unused suffix of a row.

    Each lane starts below P and adds at most n products below P**2.
    The bound below prevents carries between lanes. Pivots have unit
    leading entry, which we discard when we pass to the next column.
    """
    basis = {}
    n = len(rows[0])
    assert (n + 1)*P**2 < (1 << 64)
    mask = (1 << 64) - 1
    def pack(a):
        return int.from_bytes(struct.pack('<%dQ' % len(a), *a), 'little')
    for i, row in enumerate(rows):
        if i == len(rows)-1:
            sub = sum(k < n-1 for k in basis)
        r = pack([x % P for x in row])
        for j in range(n):
            c = (r & mask) % P
            r >>= 64
            if not c:
                continue
            if j not in basis:
                inv = pow(c, -1, P)
                size = n-j-1
                tail = struct.unpack('<%dQ' % size, r.to_bytes(8*size, 'little'))
                basis[j] = pack([x * inv % P for x in tail])
                break
            r += (P-c) * basis[j]
    return len(basis), sub


def images(lists):
    return sorted({frozenset(a) for a in product(*lists) if len(set(a)) == len(a)},
                  key=sorted)


A, B, C = (list(range(i, i+3)) for i in (0, 3, 6))
e, q = 9, 10
X = images([A, B, C+[e], A+B+[e,q]])
pools = [A, B, C, [e], [q]]
types = [tuple(len(x.intersection(p)) for p in pools) for x in X]
G = (1, 1, 1, 1, 0)


def local():
    """O and T count compatible y avoiding both x,z, by use of q in y.
    The second and fourth entries multiply these counts by local overlap
    excluding q. The membership of q will be treated globally.
    """
    def entry(x,z):
        l = len((x & z) - {q})
        o,t = (sum((q in y) == flag and not y & (x | z) for y in X)
               for flag in [False,True])
        return o, o*l, t, t*l
    # Compute simultaneous avoidance once per union.
    def counts(u):
        o = t = 0
        for y in X:
            if not u & y:
                if q in y:
                    t += 1
                else:
                    o += 1
        return o, t
    hist = {u:counts(u) for u in {x | z for x in X for z in X}}
    m = []
    for x in X:
        row = []
        for z in X:
            o,t = hist[x | z]
            l = len((x & z) - {q})
            row.append((o,o*l,t,t*l))
        m.append(row)
    assert all(m[i][i] == entry(x,x) for i,x in enumerate(X))
    return m


def restrict(data,mode):
    """On one pool take the constant vector or the difference 1_0-1_1.
    Rotating the latter gives a second independent copy. The two copies
    and the constant span the three choices of a singleton or a pair.
    Verify every projected output coordinate, including all zero entries.
    """
    def value(x):
        return prod(int(p[0] in x)-int(p[1] in x)
                    for p, bit in zip(pools[:3],mode) if bit)
    f = [value(x) for x in X]
    labels = sorted({k for k,b in zip(types,f) if b})
    result = {}
    for a in labels:
        col = [(i,b) for i,(k,b) in enumerate(zip(types,f)) if k == a and b]
        for i,row in enumerate(data):
            out = tuple(sum(b*row[j][s] for j,b in col) for s in range(4))
            if not f[i]:
                assert out == (0,0,0,0)
            else:
                value_at_type = tuple(f[i]*x for x in out)
                assert result.setdefault((types[i],a),value_at_type) == value_at_type
    return labels, result


def gram(mats):
    """One block for the Gram matrix built directly from pairs of columns.
    Yesterday can use q only if neither column does. With 31 names and
    12 used on each side there are 8+|intersection| admissible bans.
    """
    triples = list(product(*(labels for labels,_ in mats)))
    triples = [t for t in triples if sum(a[-1] for a in t)<=1]
    triples.sort(key=lambda t:t==(G,G,G))
    assert triples[-1] == (G,G,G)
    flags = [sum(a[-1] for a in t) for t in triples]
    blocks = [val for _,val in mats]
    result = []
    for x,u in zip(triples,flags):
        row = []
        for z,v in zip(triples,flags):
            O,OI,T,TI = 1,0,0,0
            for block,a,b in zip(blocks,x,z):
                o,oi,t,ti = block[a,b]
                O,OI,T,TI = (O*o, OI*o+O*oi, T*o+O*t,
                             TI*o+T*oi+OI*t+O*ti)
            val = (8+u*v)*O+OI
            if not u and not v:
                val += 8*T+TI
            row.append(val)
        result.append(row)
    return result


def body():
    data = local()
    # Interchanging A and B in a group and permuting groups preserve all
    # counts. Sum the multiplicities of these symmetries explicitly.
    reps = {m:restrict(data,m) for m in product((0,1),repeat=3) if m[0]<=m[1]}
    dim = full = reduced = count = largest = 0
    for triple in combinations_with_replacement(reps,3):
        mult = 6 // prod(factorial(n) for n in Counter(triple).values())
        mult *= prod(2**(sum(m)+int(m[0]!=m[1])) for m in triple)
        mat = gram([reps[m] for m in triple])
        rank,subrank = (plain if '--plain' in sys.argv else packed)(mat)
        count += 1
        largest = max(largest,len(mat))
        dim += mult*len(mat)
        full += mult*rank
        reduced += mult*subrank
    ordinary = sum(q not in x for x in X)
    assert dim == ordinary**3+3*(len(X)-ordinary)*ordinary**2
    print('Body: blocks, largest, columns, ranks (full, excluding GGG):',
          count,largest,dim,full,reduced)
    return full,reduced


def opening(active):
    """Real witnesses for the opening increment, using only outside columns."""
    base = next(x for x in X if q not in x)
    cols = []
    for i,x in product(range(3),X):
        xs = [base]*3
        xs[i] = x
        cols.append([int(j in s) for s in xs for j in range(q)]
                    +[int(q in x)]+[1,1,1,0,0,0,0])
    # Construct an integer h annihilated by every ordinary previous set.
    # Its third tensor power times a final-block difference contributes
    # six extra marginal directions, all supported outside the safe group.
    h = {x:(1 if k==G else -2) for x,k in zip(X,types)
         if e in x and q not in x and A[0] in x and B[0] in x}
    assert all(sum(v for x,v in h.items() if not x & y)==0 for y in X if q not in y)
    scale = sum(h.values())**3
    assert scale
    for x in active:
        if len(x & set(A))==2:
            cols.append([0]*31+[scale*(int(i in x)-int(i in A)) for i in range(7)])
    return plain(cols)[0]


def main():
    full,sub = body()
    tail = images([A,list(range(7)),list(range(7))])
    active = [x for x in tail if any(not x & y for y in tail)]
    assert plain([[int(not x&y) for y in active] for x in active])[0]==len(active)
    safe = sum(len(x & set(A))==1 for x in active)
    add = opening(active)
    r = len(active)*full + add
    r0 = safe*sub + (len(active)-safe)*full + add
    print('Opening increment and rank lower bounds (all, outside):',add,r,r0)
    assert (add,r,r0)==(37,59_989_447,59_648_275)


if __name__ == '__main__':
    main()
