"""Finite checks for the tree-budget chapters. Python 3.10+, standard library.

A mask at a slot is the set of possible star-edge values in that role.
At n=4, bit t means that subtotal t is available. Sums are truncated at 3.
A development or implementation error should cause an assertion to fail.
"""

from functools import lru_cache
from itertools import combinations, product
from math import comb

if not __debug__:
    raise SystemExit("Enable assertions by running without -O.")


def matchings(r):
    # The reserve slot is r. A uses one ordinary slot. B can use the reserve.
    return [(a, b) for a in range(r) for b in range(r + 1) if a != b]


def pattern(r, w):
    a, b = w
    return tuple("A" if i == a else "B" if i == b else "-"
                 for i in range(r + 1))


def forced():
    # Enumerate original slot tests, not just the proposed private columns.
    for r in range(3, 11):
        R = matchings(r)
        singles = set()
        for i, j in combinations(range(r), 2):
            for required in (r, i, j):
                for failure in [None, *range(r)]:
                    eligible = [w for w in R if set(w) <= {i, j, r}
                                and required in w and w[0] != failure]
                    if len(eligible) == 1:
                        singles.add(eligible[0])
                    if failure is None:
                        assert any(w[1] == r for w in eligible)
        assert singles == set(R)
        if r == 3:
            full = [(w, z) for w in R for z in product(range(4), repeat=4)
                    if sum(z) < 4]
            assert len(full) == 9 * comb(7, 4) == 315
            assert len({(w, sum(z)) for w, z in full}) == 36
    print("All slot rows forced for r=3..10. At r=3, n=4: 315 rows, 36 classes.")


def options(roles):
    # One mandatory zero row per role. At most one distinct positive value
    # may be present at this star, even with extra rows at the parent unit.
    for mask in range(1 << len(roles)):
        cost = max(0, mask.bit_count() - 1)
        for x in ([0] if mask == 0 else [1, 2, 3]):
            yield cost, {a: 1 | (1 << x) if mask >> i & 1 else 1
                         for i, a in enumerate(roles)}


@lru_cache(None)
def sums(a, b):
    return sum(1 << t for t in range(4)
               if any((a >> i) & (b >> (t - i)) & 1 for i in range(t + 1)))


@lru_cache(None)
def subsets(mask):
    return sorted((x for x in range(1, 16, 2) if x & mask == x),
                  key=int.bit_count)


def four_slots():
    W = [pattern(3, w) for w in matchings(3)]
    P = sorted({w[:2] for w in W})
    Q = sorted({w[2:] for w in W})
    assert (len(P), len(Q)) == (7, 5)
    edges = [(P.index(w[:2]), Q.index(w[2:])) for w in W]
    left_neighbors = [[i for i, j in edges if j == b] for b in range(len(Q))]
    assert sum(2 ** p.count("-") for p in P) == 14
    assert sum(2 ** q.count("-") for q in Q) == 11
    assert all(2 ** (P[i].count("-") + Q[j].count("-")) == 4 for i, j in edges)

    def within_caps(L, R):
        # Once the left subsets have been chosen, the five right projections
        # can all be optimized independently, sharing the same fixed units.
        for A in product(*(subsets(x) for x in L)):
            if sum(x.bit_count() for x in A) > 14:
                continue
            need = 0
            for j, mask in enumerate(R):
                good = (y.bit_count() for y in subsets(mask)
                        if all(sums(A[i], y) == 15 for i in left_neighbors[j]))
                need += next(good, 12)
                if need > 11:
                    break
            if need <= 11:
                return True
        return False

    counts = [[0] * 3 for _ in range(3)]
    regular, spare = list(options("-AB")), list(options("-B"))
    for assignment in product(regular, regular, regular, spare):
        cost = sum(c for c, _ in assignment)
        if cost > 2:
            continue
        counts[cost][0] += 1
        a, b, c, d = (o for _, o in assignment)
        L = [sums(a[u], b[v]) for u, v in P]
        R = [sums(c[u], d[v]) for u, v in Q]
        if all(sums(L[i], R[j]) == 15 for i, j in edges):
            counts[cost][1] += 1
            counts[cost][2] += int(within_caps(L, R))
    assert counts == [[7000, 0, 0], [21900, 4, 0], [31410, 30, 0]]
    print("Four-slot counts (assignments, loose, tight), costs 0..2:", counts)

    # Check an explicit solution at cost 3. Zero-based slots 0,1,2,3.
    # A stored child row is an actual pair of role and star-edge number.
    def half(p):
        rows = {0: tuple((v, 0) for v in p)}
        rows[1 if "B" in p else 2] = tuple((v, int(v != "B")) for v in p)
        return rows

    left, right = {p: half(p) for p in P}, {q: half(q) for q in Q}
    assert sum(map(len, left.values())) == 14
    assert sum(map(len, right.values())) == 10
    units = [set() for _ in range(4)]
    root = set()
    for w in W:
        for target in range(4):
            z = target % 2 if "B" in w[:2] else target // 2 * 2
            row = left[w[:2]][z] + right[w[2:]][target - z]
            assert tuple(v for v, _ in row) == w
            assert sum(x for _, x in row) == target
            root.add(row)
            for pool, item in zip(units, row):
                pool.add(item)
    assert len(root) == 36
    assert [len(pool) for pool in units] == [5, 5, 5, 3]
    print("Repaired table: unit pools 5,5,5,3; halves 14,10; root 36.")


def interval():
    # For every matching and every target, explicitly recover the original
    # star edges in both constructions, checking the required local roles.
    A = [1]
    z = []
    for j in range(11):
        z.append(A[max(0, j - 2)])
        A.append(A[-1] + z[j])
    assert A[2:10] == [3, 4, 6, 9, 13, 19, 28, 41]
    checked = 0
    for d in range(2, 10):
        n = A[d]
        r = d + 1
        poles = range(d + 2)
        assert z[d + 1] < n
        for w in matchings(r):
            roles = pattern(r, w)
            for target in range(n):
                vals = [0] * (d + 2)
                rem = target
                for i in reversed(poles):
                    if roles[i] == "-" and z[i] <= rem:
                        rem -= z[i]
                        vals[i] = z[i]
                assert rem == 0 and sum(vals) == target
                checked += 1
            first = next(i for i in range(3) if roles[i] == "-")
            for target in range(1 << d):
                vals = [0] * (d + 2)
                vals[first] = target & 1
                for i in range(3, d + 2):
                    vals[i] = target & (1 << (i - 2))
                assert sum(vals) == target
                assert all(roles[i] == "-" or not vals[i] for i in range(3))
                checked += 1
    print("Widths at d=2..9:", A[2:10], "Recovered rows:", checked)


if __name__ == "__main__":
    forced()
    four_slots()
    interval()
