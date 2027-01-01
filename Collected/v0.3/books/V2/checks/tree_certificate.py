"""Generate evidence/tree.json for the four-slot calculation in Volume II.

Run with Python 3.11, standard library, assertions enabled.
An optional argument selects a different output file.
"""
from collections import Counter
from itertools import combinations, product
from pathlib import Path
import json
import sys

if not __debug__:
    raise SystemExit("Please run without -O or -OO.")

ROLES = ("-AB", "-AB", "-AB", "-B")
TARGETS = {0, 1, 2, 3}
PATTERNS = sorted(
    "".join("A" if i == a else "B" if i == b else "-" for i in range(4))
    for a in range(3) for b in range(4) if a != b
)
LEFT = sorted({p[:2] for p in PATTERNS})
RIGHT = sorted({p[2:] for p in PATTERNS})
assert (len(PATTERNS), len(LEFT), len(RIGHT)) == (9, 7, 5)


def choices(roles):
    """Each role has zero. All active roles share one positive value."""
    for k in range(len(roles) + 1):
        for active in combinations(roles, k):
            for value in ((1, 2, 3) if k else (0,)):
                yield max(0, k - 1), {r: value if r in active else 0 for r in roles}


def half_sums(pair, units):
    x, y = (u[r] for u, r in zip(units, pair))
    return {0, x, y, x + y} & TARGETS


def covers(left, right):
    return TARGETS <= {x + y for x in left for y in right}


def subsets(s):
    positive = sorted(s - {0})
    for n in range(len(positive) + 1):
        for t in combinations(positive, n):
            yield [0, *t]


def floor_sizes(this, other, reverse=False):
    """Independent per-projection size minima against the unrestricted other half."""
    lower = {}
    for key, values in this.items():
        relevant = [v for k, v in other.items()
                    if (k + key if reverse else key + k) in PATTERNS]
        lower[key] = next(len(z) for z in subsets(values) if all(
            covers(z, v) for v in relevant))
    return lower


def best_right(L, R):
    """Search left pools of size at most 14. Optimize rightward once per projection."""
    left_options = {}
    for p in LEFT:
        left_options[p] = [s for s in subsets(L[p])
                           if all(covers(s, R[q]) for q in RIGHT if p + q in PATTERNS)]
    best = None
    for candidate in product(*(left_options[p] for p in LEFT)):
        left_size = sum(map(len, candidate))
        if left_size > 14:
            continue
        left = dict(zip(LEFT, candidate))
        right = {}
        for q in RIGHT:
            # The full R[q] always suffices here by the filter above.
            right[q] = next(s for s in subsets(R[q]) if all(
                covers(left[p], s) for p in LEFT if p + q in PATTERNS))
        right_size = sum(map(len, right.values()))
        if best is None or right_size < best["right_size"]:
            best = dict(left_size=left_size, right_size=right_size,
                        left=left, right=right)
    return best


def lower_bound():
    counts = [[0, 0, 0] for _ in range(3)]
    survivors = []
    for selection in product(*(choices(roles) for roles in ROLES)):
        cost = sum(c for c, _ in selection)
        if cost > 2:
            continue
        counts[cost][0] += 1
        units = [u for _, u in selection]
        L = {p: half_sums(p, units[:2]) for p in LEFT}
        R = {q: half_sums(q, units[2:]) for q in RIGHT}
        if not all(covers(L[w[:2]], R[w[2:]]) for w in PATTERNS):
            continue
        counts[cost][1] += 1
        witness = best_right(L, R)
        minimum = None if witness is None else witness["right_size"]
        counts[cost][2] += int(minimum is not None and minimum <= 11)
        survivors.append(dict(cost=cost, units=units,
                              left_floor=floor_sizes(L, R),
                              right_floor=floor_sizes(R, L, reverse=True),
                              minimum_right_given_left_14=minimum,
                              optimum=witness))
    assert counts == [[7000, 0, 0], [21900, 4, 0], [31410, 30, 0]]
    return counts, survivors


def construction():
    # The half containing B contributes the low bit. The other half contributes
    # twice the high bit. Coordinates are original star values in slot order.
    root = {}
    for w in PATTERNS:
        rows = []
        for target in range(4):
            row = []
            for half in (w[:2], w[2:]):
                bit = target % 2 if "B" in half else target // 2
                row.extend(0 if role == "B" else bit for role in half)
            assert sum(row) == target
            rows.append(row)
        root[w] = rows
    return dict(cost=3, unit_sizes=[5, 5, 5, 3], left_size=14, right_size=10,
                root_size=36, rows_by_pattern_and_target=root)


def main(path):
    counts, survivors = lower_bound()
    result = dict(format="four-slots-v1", slots=["0", "1", "2", "*"],
                  roles=list(ROLES), targets=sorted(TARGETS), budgets=[14, 11],
                  count_columns=["all", "loose", "both_caps"],
                  counts_by_cost=counts, loose_survivors=survivors,
                  construction=construction())
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_bytes((json.dumps(result, indent=2, sort_keys=True) + "\n").encode("utf8"))
    print("Counts by cost (all, loose, both caps):", counts)
    print("Minimum right size under left cap 14; None means impossible:",
          dict(Counter(r["minimum_right_given_left_14"] for r in survivors)))
    print("Wrote", path.name)


if __name__ == "__main__":
    destination = Path(__file__).resolve().parents[1] / "evidence" / "tree.json"
    if len(sys.argv) > 2:
        raise SystemExit("Usage: python tree_certificate.py [output.json]")
    main(Path(sys.argv[1]) if len(sys.argv) == 2 else destination)
