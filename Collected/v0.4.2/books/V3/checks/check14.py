"""Independent finite cross-checks for Section 14. Python 3.11, standard library.

Matrices have yesterday's occupancies as rows and today's as columns. The
rank checks use GF(5) for lower bounds, with integer or rational null vectors
for the other direction. No archived data or project modules are imported.
"""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, product
from math import prod


def rank5(rows):
    pivots = {}
    for row in rows:
        x = [c % 5 for c in row]
        for j, c in enumerate(x):
            if not c:
                continue
            if j not in pivots:
                inv = pow(c, -1, 5)
                pivots[j] = [t * inv % 5 for t in x[j:]]
                break
            x[j:] = [(u - c*v) % 5 for u, v in zip(x[j:], pivots[j])]
    return len(pivots)


def actual_first_block():
    """Build the five literal lists, then forget the board order."""
    a, b, c, e, q = map(frozenset, (range(3), range(3, 6), range(6, 10),
                                    range(10, 13), [13]))
    lists = [a, b, c | e, a | b | e, e | q]
    mult = Counter(frozenset(t) for t in product(*lists) if len(set(t)) == 5)
    ordinary = [x for x in mult if not x & q and not e <= x]
    extra = [x for x in mult if q <= x and all(len(x & s) == 1 for s in (a,b,c,e))]
    # Hold yesterday's C name fixed at 6 for both additional tests.
    u = [x for x in extra if 6 in x]
    p = [x for x in ordinary if len(x & a) == 2 and 6 in x]
    assert len(ordinary) == 378 and len(u) == len(p) == 27
    assert all(mult[x] == (4 if not x & c else 2) for x in ordinary)
    def row(y):
        return [int(x.isdisjoint(y)) for x in ordinary]
    n = list(map(row, ordinary))
    included = [[s-t for s, t in zip(row(y), row(y | {7}))] for y in p]
    ranks = rank5(n), rank5(n+list(map(row, u))), rank5(n+included)
    assert ranks == (351, 378, 378)
    return ranks


def shapes(R, M):
    # A shape records the C name (or None) followed by pool sizes in A and E.
    one = (1,) * R
    for z in range(M):
        yield z, one + (2,)
    for j in range(R):
        dbl = tuple(1 + int(i == j) for i in range(R))
        yield None, dbl + (2,)
        for z in range(M):
            yield z, dbl + (1,)


def block_modes(R, M):
    """Resolve all name coordinates in an integer basis.

    Each three-name coordinate uses (1,1,1), (1,-1,0), (1,0,-1). The last
    two give identical scalars. Rows of the small matrix are obtained by
    disjointness on actual subsets, not the reduced kernel equations.
    """
    names = frozenset(range(3))
    options = {1: [{i} for i in names], 2: [names - {i} for i in names]}
    scalars = {}
    for i, j in product((1, 2), repeat=2):
        for mode, vec in enumerate(((1,1,1), (1,-1,0), (1,0,-1))):
            y = [sum(w for w, x in zip(vec, options[j]) if x.isdisjoint(t))
                 for t in options[i]]
            assert all(t == y[0]*w for t, w in zip(y, vec))
            key = (i, j, bool(mode))
            assert scalars.setdefault(key, y[0]) == y[0]
    matrix_index = list(shapes(R, M))
    nr = len(matrix_index)
    p0 = (0, (2,)+(1,)*R)
    u0 = (0, (1,)*(R+1))  # yesterday also used q, absent in all current columns
    total = nullity = 0
    for mode in product((False, True), repeat=R+1):
        def row(y, ban=None):
            z, sizes = y
            return [0 if c is not None and c in (z, ban) else
                    prod(scalars[i,j,t] for i,j,t in zip(sizes, d, mode))
                    for c, d in matrix_index]
        n = list(map(row, matrix_index))
        u = row(u0)
        l = [x-y for x, y in zip(row(p0), row(p0, 1))]
        # Clear the denominator R-1 in the proposed rational null vector.
        h = [-(M-1)*scalars[1,1,mode[d.index(2)]] if z is None
             else (R-1 if d[-1] == 2 else 0) for z, d in matrix_index]
        assert all(sum(x*t for x, t in zip(a, h)) == 0 for a in n)
        assert rank5(n) == nr-1
        assert rank5(n+[u]) == rank5(n+[l]) == nr
        multiplicity = 2**sum(mode)
        total += nr*multiplicity
        nullity += multiplicity
    assert (total, nullity) == {(2,4): (378,27), (7,3): (203391,6561)}[R,M]
    return total-nullity, total, total


def final_layers():
    # A small illustration of the two-layer inversion, not a full-size instance.
    h, f = range(5), range(5, 9)
    cols = [set(x+y) for j in (0, 1) for x in combinations(h, 2+j)
            for y in combinations(f, 2-j)]
    assert rank5([[int(x.isdisjoint(y)) for x in cols] for y in cols]) == len(cols) == 100


def incident_rows():
    """Enumerate every G,D cell through one changed point for b=3.

    The E omissions and the final occupancy are held fixed. In every A pool
    the active name is zero. Doubled coordinates list actual chosen names.
    """
    def choices(R, M):
        base = ((0,),)*R
        for c in range(M):
            yield 'G', c, base, Q(1)
        for j in range(R):
            for k in (1, 2):
                yield 'D', None, base[:j]+((0,k),)+base[j+1:], -Q(M-1,R-1)
    diff = Counter()
    seen = set()
    for triple in product(choices(2,4), choices(7,3), choices(7,3)):
        key = tuple((c, row) for _, c, row, _ in triple)
        assert key not in seen
        seen.add(key)
        corners = [0]
        for _, _, row, _ in triple:
            for pair in row:
                if len(pair) > 1:
                    corners = [s+t for s in corners for t in pair]
        assert corners.count(0) == 1
        avg = sum(Q(5,3) if s == 0 else -1 for s in corners)/len(corners)
        coeff = prod(t[-1] for t in triple)
        before, after = 1-coeff, 1+coeff*avg
        assert before >= 0 and after >= 0
        diff[''.join(t[0] for t in triple)] += int(after > 0)-int(before > 0)
    assert len(seen) == 2312
    assert diff == Counter(GGG=36, DGG=-36, DDG=168, DGD=168)
    return sum(diff.values())


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    final_layers()
    assert actual_first_block() == block_modes(2,4)
    print('Section 14: small final matrix rank 100. R=2, M=4 ranks 351, 378, 378.')
    print('R=7, M=3 ranks:', *block_modes(7,3))
    increment = incident_rows()
    print('Rows through the changed point: 2312. Net increments:', increment, 3*increment)
