"""Independent finite controls and examples for Sections 5 and 6.
In version 0.2 the structural argument is given in the manuscript.
These tests reproduce the finite counts of version 0.1.
"""
from itertools import combinations, permutations, product
from collections import Counter


def require(test, *info):
    if not test:
        raise AssertionError(info)


def edge(a, b):
    return (a, b) if a < b else (b, a)


def graphs(n):
    """Allowed edges, rejecting a forbidden 3-edge path with allowed ends."""
    edges = tuple(combinations(range(n), 2))
    tests = set()
    ids = {e: 1 << i for i, e in enumerate(edges)}
    for x, y, z, t in permutations(range(n), 4):
        path = ids[edge(x, y)] | ids[edge(y, z)] | ids[edge(z, t)]
        tests.add((ids[edge(x, t)], path))
    closed = {}
    for mask in range(1 << len(edges)):
        if any(mask & ends and not (mask & chain) for ends, chain in tests):
            continue
        closed[mask] = frozenset(e for e in edges if mask & ids[e])
    return edges, closed


def eligible(X, n):
    return ((0, 1) not in X and
            all((0, v) in X or (1, v) in X for v in range(2, n)))


def possible_pair(X, Y, ground):
    return any((a, b) in X and (c, d) in Y
               for a, b, c, d in permutations(ground) if a < b and c < d)


def check_four():
    edges, gs = graphs(4)
    V = frozenset(range(4))
    require(len(gs) == 34)
    failures = []
    for ix, X in gs.items():
        if not eligible(X, 4):
            continue
        for iy, Y in gs.items():
            if (2, 3) not in Y or possible_pair(X, Y, V):
                continue
            bit = None
            for t in product((0, 1), repeat=3):
                b = (0,) + t
                h = (1 ^ b[1], b[2] ^ b[3])
                if all(b[i] ^ b[j] == k for G, k in zip((X, Y), h) for i, j in G):
                    bit = ''.join(map(str, b)) + '/' + ''.join(map(str, h))
                    break
            require(bit is not None)
            failures.append((ix, iy, bit))
            for G, H in ((X, Y), (Y, X)):
                for x, y in permutations(V, 2):
                    if edge(x, y) in G:
                        continue
                    other = V - {x, y}
                    if tuple(sorted(other)) in H:
                        continue
                    require((ix, iy) in {(12, 33), (18, 33)})
                    # We may replace y by a if (x,a) leaves a true pair in H.
                    require(any(edge(x, a) not in G and edge(a, u) not in G
                                and edge(u, y) not in G and edge(u, y) in H
                                for a, u in permutations(other)))
    require(failures == [(12, 33, '0011/10'), (12, 51, '0110/01'),
                        (18, 33, '0011/10'), (18, 45, '0101/01'),
                        (30, 33, '0011/10'), (38, 38, '0100/00'),
                        (56, 56, '0111/00')], failures)
    print("Four vertices. Closed graphs and locked pairs:", len(gs), len(failures))


def check_six():
    edges, gs = graphs(6)
    V = frozenset(range(6))
    first = [g for g in gs.values() if eligible(g, 6)]
    second = [g for g in gs.values() if (2, 3) in g]
    third = [g for g in gs.values() if (4, 5) in g]
    require((len(gs), len(first), len(second), len(third)) == (924, 194, 681, 681))
    splits = [(e, f, tuple(sorted(V.difference(e, f))))
              for e, f in product(edges, repeat=2) if not set(e).intersection(f)]
    require(len(splits) == 90)
    tested = locked = 0
    for X in first:
        # Remove a triple only with a witnessed repair fixing 45 or 23.
        ys = [Y for Y in second if not possible_pair(X, Y, (0, 1, 2, 3))]
        zs = [Z for Z in third if not possible_pair(X, Z, (0, 1, 4, 5))]
        for Y, Z in product(ys, zs):
            tested += 1
            if any(e in X and f in Y and g in Z for e, f, g in splits):
                continue
            locked += 1
            # Obtain the cut directly from its three anchors in X.
            hx = 1 ^ int((0, 1) in X) ^ int((0, 2) in X) ^ int((1, 2) in X)
            b = (0,) + tuple(1 ^ hx ^ int((0, j) in X) for j in range(1, 6))
            h = (hx, b[2] ^ b[3], b[4] ^ b[5])
            for M, mode in zip((X, Y, Z), h):
                require(all(((i, j) in M) == ((b[i] ^ b[j]) == mode) for i, j in edges))
            require((b[0] ^ b[1]) != hx)
            for j in (2, 4):
                anchors = b[0] + b[1] + b[j] + b[j+1]
                require(0 < anchors < 4)
                if hx or h[j//2]:
                    require(anchors == 2)
    require((tested, locked) == (18256, 17))
    total = len(first) * len(second) * len(third)
    print("Six vertices. All triples, after pruning, locked:", total, tested, locked)


def tight_example():
    assigned = ((1, 4), (2, 3), (5, 6))
    parts = [{0, 1, 2, 3}, {0, 1, 2, 3}, {1, 2, 3}]
    answers = set()
    for free in (0, 2):
        for p in permutations(sorted(set(range(7)) - {free})):
            pairs = tuple(edge(x, y) for x, y in zip(p[::2], p[1::2]))
            if all((x in side) == (y in side) for (x, y), side in zip(pairs, parts)):
                require(free == 2 and all(x != y for x, y in zip(pairs, assigned)))
                answers.add(pairs)
    require(len(answers) == 6 and ((1, 3), (4, 5), (0, 6)) in answers)
    print("Seven slots. All genuine assignments change three pairs:", len(answers))


def words(r, model):
    m = 2**r
    return [tuple((a & j).bit_count() % 2 ^ (u if j == 0 or model == 'B' else 0)
                  for j in range(m))
            for a, u in product(range(m), (0, 1))]


def assignments(W):
    """Build the personnel/time/provider records, then enumerate exact covers.

    A leaf with only one open time is taken next. This is exhaustive, since
    the schedule must assign some currently legal record to that person.
    """
    m = len(W[0])
    end = len(W) * (m-1) + 1
    rows = [[] for _ in range(end+1)]
    for i, word in enumerate(W):
        start = 1 + i * (m-1)
        for merchant in (0, end):
            rows[0].append((start, merchant, (0, word[0])))
        for j in range(1, m):
            p = start + j-1
            rows[p].append((p, p, None))
            rows[p].append((p+1 if j < m-1 else 0, p, (j, word[j])))
    rows[end] = [(end, 0, None), (end, end, None)]
    require(sum(map(len, rows)) == 4*m*m + 2)
    def visit(people, times, providers, names):
        if not people:
            yield names
            return
        def open_records(i):
            return [(t, v, f) for t, v, f in rows[i] if t not in times and v not in providers]
        # The center is mandatory. Once chosen, use the most constrained person.
        if 0 in people:
            who, opts = 0, open_records(0)
        else:
            _, who, opts = min((len(opts), i, opts) for i in people
                               for opts in (open_records(i),))
        for t, v, f in opts:
            yield from visit(people - {who}, times | {t}, providers | {v},
                             names if f is None else names | {f})
    return Counter(visit(set(range(end+1)), set(), set(), frozenset()))


def separation(r):
    m = 2**r
    names = list(product(range(m), (0, 1)))
    totals = []
    for model in ('A', 'B'):
        W = words(r, model)
        F = [frozenset(enumerate(w)) for w in W]
        require(len(set(F)) == 2*m)
        if r <= 3:
            require(assignments(W) == Counter(F + F))
        stats = [sum(s.isdisjoint(ban) for s in F)
                 for k in (0, 1, 2) for ban in combinations(names, k)]
        totals.append(stats)
        optimum = r+1 if model == 'A' else 2
        require(all(frozenset.intersection(*batch) for batch in combinations(F, optimum-1)))
        require(any(not frozenset.intersection(*batch) for batch in combinations(F, optimum)))
    require(totals[0] == totals[1])
    print("Words. r, matched statistics, minimum A, minimum B:", r, len(totals[0]), r+1, 2)


if __name__ == '__main__':
    check_four()
    check_six()
    tight_example()
    for rank in (2, 3, 4):
        separation(rank)
