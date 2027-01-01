"""Volume II, Sections 11 and 12. Python 3.10+, standard library only.

Run python -B replay.py with assertions enabled. Enumerate original slot
assignments, all requests at pressure at most two and the displayed
witnesses. This tests the examples, not the general upper bound.
"""
from collections import Counter
from itertools import combinations_with_replacement, product


def assignments(*choices):
    return {row for row in product(*choices) if len(set(row)) == len(row)}


def classes(capacity):
    return [i for i, c in enumerate(capacity) for _ in range(c)]


def signature(row, capacity):
    label = classes(capacity)
    use = Counter(label[v] for v in row)
    return row[0], tuple(use[i] for i in range(len(capacity)))


def requests(capacity):
    n = len(capacity)
    for size in range(3):
        for units in combinations_with_replacement(range(2*n), size):
            p = tuple(units.count(i) for i in range(n))
            r = tuple(units.count(n+i) for i in range(n))
            if all(p[i]+r[i] <= capacity[i] for i in range(n)):
                for failed in (None, 0, 1):
                    yield p, r, failed


def incidence(rows, capacity):
    data = {row: signature(row, capacity) for row in rows}
    return {
        (p, r, failed): {
            row for row, (a, x) in data.items()
            if a != failed and all(lo <= v <= c-res for v, c, res, lo
                                   in zip(x, capacity, p, r))
        } for p, r, failed in requests(capacity)
    }


def check_four():
    capacity = (2, 3, 3, 3, 3)
    outside = range(2, sum(capacity))
    rows = assignments((0, 1), outside, outside, (0, 1))
    cols = incidence(rows, capacity)
    groups = []
    for anchor in (0, 1):
        for i, j in combinations_with_replacement(range(1, 5), 2):
            r = tuple((i, j).count(k) for k in range(5))
            groups.append(cols[(0,)*5, r, 1-anchor])
    assert len(groups) == 20 and all(groups)
    assert set.union(*groups) == rows and sum(map(len, groups)) == len(rows)
    table = {min(group) for group in groups}
    assert len(table) == 20
    assert all(not col or table & col for col in cols.values())
    print("Four workers:", len(rows), "rows,", len(cols),
          "requests, 20 disjoint forced groups and a 20-row table.")


def projections(rows):
    return tuple(len({tuple(row[i] for i in indices) for row in rows})
                 for indices in ((0,), (1,), (2,), (0, 1), (0, 2),
                                 (1, 2), (0, 1, 2)))


def check_thirteen():
    capacity = (2, 2, 3, 3, 3)
    shared = {0, 1, 7, 8, 9, 10, 11, 12}
    p = assignments((0, 1), shared | {2, 3, 4, 5}, shared | {4, 5})
    q = assignments((0, 1), shared | {2, 4, 5, 6}, shared | {2, 4})
    assert len(p) == len(q) == 180
    assert Counter(signature(r, capacity) for r in p) == Counter(
        signature(r, capacity) for r in q)
    rename = {2: 5, 3: 6, 4: 4, 5: 2, 6: 3}
    assert {tuple(rename.get(x, x) for x in r) for r in p} == q
    assert projections(p) == projections(q) == (2, 12, 10, 22, 18, 108, 180)
    cp, cq = (incidence(rows, capacity) for rows in (p, q))
    assert len(cp) == 198 and cp.keys() == cq.keys()
    assert all(len(cp[k]) == len(cq[k]) for k in cp)
    assert sum(map(bool, cp.values())) == 192
    assert all(bool(col) == (res[0] != 2 and req[1] != 2)
               for (res, req, _), col in cp.items())
    witness = {(a, b, c) for a in (0, 1) for b, c in [
        (5, 4), (5, 8), (5, 11), (7, 8), (7, 11), (10, 11),
        (5, 2), (7, 2), (10, 2), (1-a, 4)]}
    assert witness <= q and projections(witness) == (2, 5, 4, 8, 8, 11, 20)
    assert all(not col or witness & col for col in cq.values())
    # In P, four pairwise disjoint sets of B choices per anchor force
    # eight AB pairs. Those choices are all outside D. Testing DD now
    # forces C to use slots 0 and 1 in addition to three good classes.
    forced_ab = []
    forced_c = []
    for a in (0, 1):
        def pair(i, j):
            req = tuple((i, j).count(k) for k in range(5))
            return cp[(0,)*5, req, 1-a]

        for i, j in ((2, 2), (3, 3), (4, 4), (1, 2)):
            ab = {(a, b) for _, b, c in pair(i, j)}
            assert ab and all(b >= 2 for _, b in ab)
            forced_ab.append(ab)
            if a == 0 and i == j:
                forced_c.append({c for _, b, c in pair(i, j)})
        forced_c.append({c for _, b, c in pair(0, 0) if b >= 2})
    for family, size in ((forced_ab, 8), (forced_c, 5)):
        assert len(family) == size and all(family)
        assert len(set.union(*family)) == sum(map(len, family))
    print("Thirteen slots: P and Q each have 180 rows,",
          "192/198 feasible requests and equal full projections.")
    print("P: AB <= 8 implies C >= 5. Q:", projections(witness))


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    check_four()
    check_thirteen()
