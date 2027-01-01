"""Independent checker of the four-slot certificate. Python 3.11, standard library.

Regenerate all low-cost assignments from tuples of per-role values. Check the
root by a sorted-subset-sum test. Split the intermediate feasibility problem
into four complete bipartite pieces according to which workers are on the
left. Compute the attainable budget frontier in each piece, then add frontiers.
This file does not import the certificate generator or the original checker.
"""
from collections import Counter
from itertools import product
from pathlib import Path
import json
import sys

if not __debug__:
    raise SystemExit("Please run without -O or -OO.")

ALPHABETS = ("-AB", "-AB", "-AB", "-B")
BLOCKS = (
    (("--",), ("AB",)),             # no workers on the left
    (("A-", "-A"), ("B-", "-B")),   # A only
    (("B-", "-B"), ("A-",)),        # B only
    (("AB", "BA"), ("--",)),        # both
)
ROOT = {x + y for X, Y in BLOCKS for x in X for y in Y}
assert ROOT == {"".join(w) for w in product(*ALPHABETS)
                if w.count("A") == w.count("B") == 1}
assert len(ROOT) == 9


def normalized(key):
    """A slot is a vector of additional values in the stated role order."""
    units = []
    assert len(key) == 4
    for roles, u in zip(ALPHABETS, key):
        assert set(u) == set(roles)
        assert all(type(a) is int and 0 <= a <= 3 for a in u.values())
        assert len(set(u.values()) - {0}) <= 1
        units.append(tuple(u[r] for r in roles))
    return tuple(units)


def options(n):
    # A star offers zero and at most one common nonzero value.
    for u in product(range(4), repeat=n):
        if len(set(u) - {0}) <= 1:
            yield u, max(0, n - u.count(0) - 1)


def weight(units, i, role):
    return units[i][ALPHABETS[i].index(role)]


def complete(units):
    for row in ROOT:
        width = 1
        for a in sorted(weight(units, i, r) for i, r in enumerate(row)):
            # Before the first gap, exactly 0 through width-1 are covered.
            if a > width:
                break
            width += a
        if width < 4:
            return False
    return True


def available(units, start, pattern):
    totals = {0}
    for i, role in enumerate(pattern, start):
        a = weight(units, i, role)
        totals |= {v + a for v in totals if v + a < 4}
    return totals


def can_sum(a, b):
    # For each target, one difference must be supplied by the other pool.
    return all(any(t - x in b for x in a) for t in range(4))


def subsets(allowed):
    return [frozenset(t for t in range(4) if m & (1 << t))
            for m in range(1, 16, 2)
            if all(not m & (1 << t) or t in allowed for t in range(4))]


def nondominated(pairs):
    best_right = 100
    keep = set()
    for l, r in sorted(pairs):
        if r < best_right:
            keep.add((l, r))
            best_right = r
    return keep


def component(X, Y, L, R):
    # There are at most two projections on either side per block.
    # Check all joint left and right choices inside the block, not just
    # the independently cheapest choices for each projection.
    pairs = set()
    for p in product(*(subsets(L[x]) for x in X)):
        for q in product(*(subsets(R[y]) for y in Y)):
            if all(can_sum(a, b) for a in p for b in q):
                pairs.add((sum(map(len, p)), sum(map(len, q))))
    assert pairs
    return nondominated(pairs)


def check_witness(witness, L, R, optimum):
    if optimum is None:
        assert witness is None
        return
    assert set(witness) == {"left", "right", "left_size", "right_size"}
    for side, allowed in [("left", L), ("right", R)]:
        pool = witness[side]
        assert set(pool) == set(allowed)
        for p, values in pool.items():
            assert all(type(v) is int for v in values)
            assert 0 in values and values == sorted(set(values))
            assert set(values) <= allowed[p]
        assert witness[side + "_size"] == sum(map(len, pool.values()))
    assert witness["left_size"] <= 14 and witness["right_size"] == optimum
    for row in ROOT:
        assert can_sum(witness["left"][row[:2]], witness["right"][row[2:]])


def check_survivor(units, entry):
    L = {w[:2]: available(units, 0, w[:2]) for w in ROOT}
    R = {w[2:]: available(units, 2, w[2:]) for w in ROOT}
    assert set(entry) == {"cost", "units", "left_floor", "right_floor",
                          "minimum_right_given_left_14", "optimum"}
    front = {(0, 0)}
    lowL, lowR = {}, {}
    for X, Y in BLOCKS:
        for x in X:
            lowL[x] = min(len(a) for a in subsets(L[x])
                          if all(can_sum(a, R[y]) for y in Y))
        for y in Y:
            lowR[y] = min(len(b) for b in subsets(R[y])
                          if all(can_sum(L[x], b) for x in X))
        local = component(X, Y, L, R)
        front = nondominated({(l + u, r + v) for l, r in front for u, v in local})
    assert lowL == entry["left_floor"] and lowR == entry["right_floor"]
    assert sum(lowL.values()) == min(l for l, r in front)
    assert sum(lowR.values()) == min(r for l, r in front)
    optimum = min((r for l, r in front if l <= 14), default=None)
    assert optimum == entry["minimum_right_given_left_14"]
    check_witness(entry["optimum"], L, R, optimum)
    return optimum


def check_upper(upper):
    rows = upper["rows_by_pattern_and_target"]
    assert set(rows) == ROOT
    units = [set() for _ in range(4)]
    left, right, root = set(), set(), set()
    for pattern, list_of_values in rows.items():
        assert len(list_of_values) == 4
        for t, values in enumerate(list_of_values):
            assert len(values) == 4
            assert all(type(v) is int and v in range(4) for v in values)
            assert sum(values) == t
            row = tuple(zip(pattern, values))
            root.add(row)
            left.add(row[:2])
            right.add(row[2:])
            for i, item in enumerate(row):
                units[i].add(item)
    for roles, u in zip(ALPHABETS, units):
        assert all((r, 0) in u for r in roles)
        assert len({v for _, v in u}) <= 2
    assert [len(u) for u in units] == upper["unit_sizes"] == [5, 5, 5, 3]
    assert sum(max(0, len(u)-base) for u, base in zip(units, (4, 4, 4, 3))) == upper["cost"] == 3
    assert len(left) == upper["left_size"] == 14
    assert len(right) == upper["right_size"] == 10
    assert len(root) == upper["root_size"] == 36


def main(path):
    doc = json.loads(path.read_bytes())
    assert doc["format"] == "four-slots-v1"
    assert doc["slots"] == ["0", "1", "2", "*"] and doc["roles"] == list(ALPHABETS)
    assert doc["targets"] == [0, 1, 2, 3] and doc["budgets"] == [14, 11]
    assert doc["count_columns"] == ["all", "loose", "both_caps"]
    listed = {}
    for entry in doc["loose_survivors"]:
        u = normalized(entry["units"])
        assert u not in listed
        listed[u] = entry
    counts = [[0, 0, 0] for _ in range(3)]
    hist, floors = Counter(), Counter()
    for choice in product(*(options(k) for k in (3, 3, 3, 2))):
        units, extras = zip(*choice)
        cost = sum(extras)
        if cost >= 3:
            continue
        counts[cost][0] += 1
        if not complete(units):
            continue
        counts[cost][1] += 1
        assert units in listed, ("Missing eligible pattern", units)
        entry = listed.pop(units)
        assert entry["cost"] == cost
        optimum = check_survivor(units, entry)
        l = sum(entry["left_floor"].values())
        r = sum(entry["right_floor"].values())
        floors[l, r] += 1
        # A shorter rejection certificate in this particular family: every
        # survivor violates a cap even if the opposite side retains everything.
        assert l > 14 or r > 11
        hist[cost, optimum] += 1
        if optimum is not None and optimum <= 11:
            counts[cost][2] += 1
    assert not listed, ("Ineligible entries", len(listed))
    assert counts == doc["counts_by_cost"] == [[7000,0,0],[21900,4,0],[31410,30,0]]
    check_upper(doc["construction"])
    print("PASS. Costs 0, 1, 2 (all, loose, both caps):", counts)
    print("Counts by independent (left, right) size floors:", dict(sorted(floors.items())))
    print("Counts by (cost, minimum right at left <= 14):", dict(hist))
    print("Cost 3: all 36 matching/target pairs recovered. Pools 14 and 10.")


if __name__ == "__main__":
    location = Path(__file__).resolve().parents[1] / "evidence" / "tree.json"
    if len(sys.argv) > 2:
        raise SystemExit("Usage: python verify_tree.py [input.json]")
    main(Path(sys.argv[1]) if len(sys.argv) == 2 else location)
