"""Exact checks of actual menus. Requires only Python 3.10+. Run with --json to emit replay data."""
from itertools import product, combinations_with_replacement
from pathlib import Path
from collections import Counter
import json
import sys


def binary_rank(rows):
    pivots = {}
    for row in rows:
        word = int("".join(map(str, row)), 2)
        while word:
            i = word.bit_length() - 1
            if i not in pivots:
                pivots[i] = word
                break
            word ^= pivots[i]
    return len(pivots)


def eliminate(rows):
    """Bareiss elimination with row swaps and skipping zero columns."""
    a = [list(row) for row in rows]
    n = len(a)
    assert all(len(row) == n for row in a)
    pivots, prev, sign = [], 1, 1
    for i in range(n):
        k = len(pivots)
        t = next((j for j in range(k, n) if a[j][i]), None)
        if t is None:
            continue
        if t != k:
            a[t], a[k] = a[k], a[t]
            sign *= -1
        u = a[k][i]
        pivots.append(i)
        for j in range(k + 1, n):
            b = a[j][i]
            for ell in range(i + 1, n):
                a[j][ell], rem = divmod(a[j][ell]*u - a[k][ell]*b, prev)
                assert rem == 0
        prev = u
    return pivots, sign * prev if len(pivots) == n else 0


def audit_matrix(matrix):
    rows = {tuple(r) for r in matrix if any(r)}
    cols = {c for c in zip(*matrix) if any(c)}
    pivot, det = eliminate(matrix)
    if not det:
        minor = [[matrix[i][j] for j in pivot] for i in pivot]
        det = eliminate(minor)[1]
    assert det
    return dict(counts=[len(rows), len(cols), len(pivot)], principal_minor=pivot, determinant=det)


def answer(v, columns):
    return tuple((v & c).bit_count() % 2 for c in columns)


def side_menu(types, columns):
    # Clone this same menu on L and R. Each group has its own private name.
    menu = [(answer(0, columns), answer(v, columns)) for v in types]
    raw = [row for group in menu for row in group]
    assert binary_rank(raw + raw) == 3
    assert all(any(c) for c in zip(*raw))
    assert all((r[0]^r[1], r[0]^r[2]) == r[3:] for r in raw) if len(columns) == 5 else True
    return menu


def profile(menu, bits):
    return tuple(min(2, sum(c)) for c in zip(*(menu[i][v] for i, v in enumerate(bits))))


def compat(left, right):
    return int(all(i + j >= 2 for i, j in zip(left, right)))


def string(bits):
    return "".join(map(str, bits))


def ordered_menu():
    menu = side_menu([1, 1, 2, 2, 4, 4], [1, 2, 4, 3, 5])
    vectors = list(product((0, 1), repeat=6))
    side_rules = [(i, i + 1) for i in (0, 2, 4)]
    valid = {x: profile(menu, x) for x in vectors if all(x[i] or not x[j] for i, j in side_rules)}
    left = sorted(valid, key=lambda x: (sum(x), x))
    right = [tuple(1 - t for i in (0, 2, 4) for t in (x[i+1], x[i])) for x in left]
    assert set(right) == set(left) and len(right) == len(left) == 27
    mat = [[compat(valid[x], valid[y]) for y in right] for x in left]
    assert all(mat[i][i] and not any(mat[i][i+1:]) for i in range(27))
    audit = audit_matrix(mat)
    assert audit["counts"] == [27] * 3 and audit["determinant"] == 1
    good = {int(string(x + y), 2) for x in vectors for y in vectors
            if x in valid and y in valid and compat(valid[x], valid[y])}
    assert len(good) == 216
    triples = 0
    for x, y, z in combinations_with_replacement(sorted(good), 3):
        assert ((x & y) | (y & z) | (x & z)) in good
        triples += 1
    assert triples == 1703016
    return dict(audit, menu_per_side=menu, clauses_first1_or_second0=side_rules,
                left_order=list(map(string, left)), right_order=list(map(string, right)),
                solution_count=len(good), majority_triples=triples, matrix=list(map(string, mat)))


def unrestricted(columns, expected):
    menu = side_menu([v for v in range(1, 8) for _ in range(2)], columns)
    reps, counts = {}, Counter()
    for bits in product((0, 1), repeat=len(menu)):
        p = profile(menu, bits)
        reps.setdefault(p, string(bits))
        counts[p] += 1
    pp = sorted(reps)
    mat = [[compat(p, q) for q in pp] for p in pp]
    audit = audit_matrix(mat)
    assert audit["counts"] == expected and len(pp) == expected[0]
    if len(columns) == 5:
        assert audit["determinant"] == 4
    # Three disjoint selections of ON records, each containing an entire basis twice.
    n = len(menu)
    examples = []
    for s, side in [({1, 2, 4}, 0), ({3, 5, 7}, 0), ({1, 2, 4}, 1)]:
        x = tuple(int((i // n == side) and ((i % n)//2 + 1 in s)) for i in range(2*n))
        assert compat(profile(menu, x[:n]), profile(menu, x[n:]))
        examples.append(string(x))
    assert all(trip.count("1") <= 1 for trip in zip(*examples))
    assert not compat(profile(menu, (0,)*n), profile(menu, (0,)*n))
    return dict(audit, columns=columns, menu_per_side=menu, majority_violation_L_then_R=examples,
                solution_count=sum(counts[p]*counts[q] for p in pp for q in pp if compat(p, q)),
                profiles_and_reps=[[string(p), reps[p], counts[p]] for p in pp])


def main():
    if not __debug__:
        raise RuntimeError("Do not run with -O")
    results = dict(five_majority=ordered_menu())
    for name, cols, expected in [
        ("basis", [1,2,4], [27,27,27]),
        ("four_triangle", [1,2,4,3], [42,42,36]),
        ("four_circuit", [1,2,4,7], [57,57,47]),
        ("five", [1,2,4,3,5], [70,70,51]),
        ("six", [1,2,4,3,5,6], [98,98,61]),
        ("seven", [1,2,4,3,5,6,7], [121,121,66]),
    ]:
        results[name + "_unrestricted"] = unrestricted(cols, expected)
    for name, a in results.items():
        print(name, a["counts"], "det", a["determinant"], "solutions", a["solution_count"])
    if "--json" in sys.argv:
        Path(__file__).with_name("menus.json").write_text(json.dumps(results, indent=2) + "\n", encoding="utf-8")


if __name__ == "__main__":
    main()
