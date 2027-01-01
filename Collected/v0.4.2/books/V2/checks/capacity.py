"""Sections 2 and 3. Finite checks of extremal constructions, using Python 3.11.

The upper bounds over all menus are proved in the manuscript. No search for
a worst instance is performed here.
"""
from itertools import combinations, combinations_with_replacement, product
from math import comb

if not __debug__:
    raise RuntimeError("Run without -O")


def free(n):
    # A row carries a triple and a name. Its designated column consists of
    # a count condition and the (possibly absent) single ban.
    names = list(range(n))
    zeta = n
    plain = [((0, 0, 1), None, ("Q", 1), None),
             ((1, 1, 0), None, ("Q", 0), None),
             ((2, 2, 2), None, ("U", 2), None)]
    failed = []
    for i, j in ((0, 1), (1, 0)):
        for k in (0, 1):
            failed.append(((i, i, j), k, ("Q", j), 1-k))
    for i, j in combinations(names, 2):
        if (i, j) == (0, 1):
            continue
        t = ("E", i, j)
        u = (i, i, j)
        v = u if i <= 1 else (j, j, i)
        plain.append((v if i == 2 else u, None, t, None))
        failed.extend([(u, i, t, j), (v, j, t, i)])
    for i in names[2:]:
        failed.append(((i, i, i), zeta, ("U", i), i))

    def passes(row, col):
        x, a, _, _ = row
        _, _, test, ban = col
        if ban is not None and ban == a:
            return False
        if test[0] == "Q":
            return x.count(test[1]) == 1
        if test[0] == "U":
            return x.count(test[1]) >= 2
        return test[1] in x and test[2] in x

    for family, size in [(plain, comb(n, 2) + 2), (failed, n*n)]:
        assert len(family) == size
        for x, a, _, _ in family:
            assert len(x) == 3 and set(x) <= set(names)
            assert x.count(0) <= 2 and x.count(1) <= 2
        for i, c in enumerate(family):
            assert [j for j, r in enumerate(family) if passes(r, c)] == [i]
    return len(plain), len(failed)


def graph():
    cls = (0, 0, 1, 1, 2, 2, 2, 3, 3, 3, 4, 4, 4)
    universe = {(a, b, c) for a, b, c in product(range(2), range(13), range(13))
                if len({a, b, c}) == 3}
    diagonal = [(2, 3), (4, 5), (7, 8), (10, 11)]
    first = {(a, b, c) for a in range(2)
             for b, c in diagonal + [(2, 5), (2, 8), (2, 11), (4, 8),
                                      (4, 11), (7, 11), (1-a, 3)]}
    second = {(a, b, c) for a in range(2)
              for b, c in diagonal + list(combinations((2, 4, 7, 10), 2))
              + [(1-a, 2)]}
    assert first <= universe and second <= universe
    assert len(universe) == 264 and len(first) == len(second) == 22
    assert {c for a, b, c in first} == {3, 5, 8, 11}
    assert {c for a, b, c in second} == {2, 3, 4, 5, 7, 8, 10, 11}

    def counts(row):
        return tuple(sum(cls[s] == i for s in row) for i in range(5))

    def signature(table):
        return sorted((a, counts((a, b, c))) for a, b, c in table)

    assert signature(first) == signature(second)
    columns = successful = 0
    packing = []
    for budget in range(3):
        for pressure in combinations_with_replacement(range(10), budget):
            p = [pressure.count(i) for i in range(5)]
            r = [pressure.count(5+i) for i in range(5)]
            for ban in (None, 0, 1):
                columns += 1
                answers = {w for w in universe if w[0] != ban and
                           all(r[i] <= v <= cls.count(i)-p[i]
                               for i, v in enumerate(counts(w)))}
                assert bool(answers) == bool(answers & first) == bool(answers & second)
                assert bool(answers) == (p[0] < 2)
                if ban is not None and sum(r) == 2 and r[0] in (0, 2):
                    assert answers and not any(answers & block for block in packing)
                    packing.append(answers)
                successful += bool(answers)
    assert (columns, successful) == (198, 195)
    assert len(packing) == 22 and set.union(*packing) == universe
    print("graph: 264 rows, 22 disjoint tests, 195/198 feasible, C uses 4 or 8 slots")


if __name__ == "__main__":
    for n in range(5, 13):
        print("private families", n, free(n))
    graph()
