"""Independent finite checks for the paper. Python 3.10+, standard library only."""
from itertools import combinations, product
from math import isqrt


def check(ok):
    if not ok:
        raise AssertionError("verification failed")


def induced(rows):
    """Maximum row subset with a private column for every row. Rows are bit masks."""
    best = 0

    def visit(start, seen, private):
        nonlocal best
        best = max(best, len(private))
        for i in range(start, len(rows)):
            if len(rows) - i + len(private) <= best:
                return
            new = rows[i] & ~seen
            if new and all(p & ~rows[i] for p in private):
                visit(i + 1, seen | rows[i], [p & ~rows[i] for p in private] + [new])

    visit(0, 0, [])
    return best


def lifted(rows, q):
    """Direct expansion with q symbols, only ordinary symbols on both sides."""
    return [sum((((1 << q) - 1) ^ (1 << a)) << (q * j)
                for j in range(x.bit_length()) if x >> j & 1)
            for x in rows for a in range(q)]


def criterion(rows):
    """Enumerate sets of distinct cells. Use reachability, without any name bounds."""
    cells = [(i, j) for i, row in enumerate(rows)
             for j in range(row.bit_length()) if row >> j & 1]
    best = 0
    for mask in range(1, 1 << len(cells)):
        s = [x for j, x in enumerate(cells) if mask >> j & 1]
        n = len(s)
        if 2 * n <= best:
            continue
        reach = [1 << i for i in range(2 * n)]
        active = 0
        for a, (i, _) in enumerate(s):
            for b, (_, j) in enumerate(s):
                if a != b and rows[i] >> j & 1:
                    reach[a] |= 1 << (n + b)
                    reach[n + b] |= 1 << a
                    active |= (1 << a) | (1 << b)
        score = 2 * n - active.bit_count()
        if score <= best:
            continue
        for k in range(2 * n):
            for a in range(2 * n):
                if reach[a] >> k & 1:
                    reach[a] |= reach[k]
        if all(not (reach[i] >> (n + i) & 1) for i in range(n)):
            best = score
    return best


def domination(n, columns, d):
    adj = [{i} for i in range(n)]
    required = set(range(n))
    for col in columns:
        if len(col) == 1:
            required.discard(col[0])
        elif len(col) == 2:
            a, b = col
            adj[a].add(b)
            adj[b].add(a)
        else:
            check(len(col) == 0)
    return min(sum(z) for z in product(range(d + 1), repeat=n)
               if all(sum(z[j] for j in adj[i]) >= d for i in required))


def upper(k):
    return 4 * k - (isqrt(8 * k) + 1) // 2


def matrices():
    small = 0
    for rows in product(range(8), repeat=3):
        a = induced(rows)
        b = criterion(rows)
        check(2 * a <= b <= upper(a))
        # q = 4 is merely a comparison on these instances.
        check(b == induced(lifted(rows, 4)))
        cols = [[i for i in range(3) if rows[i] >> j & 1] for j in range(3)]
        if all(len(c) <= 2 for c in cols):
            small += 1
            check((a, b) == tuple(3 * d - domination(3, cols, d) for d in (1, 2)))
    check(small == 343)
    print("3 x 3 matrices: 512, column degree <= 2:", small)
    graph = [(0, 1), (2, 3)] + [(i, 4 + 2 * a + b - 2)
                                for a in (0, 1) for b in (2, 3) for i in (a, b)]
    values = [domination(8, graph, d) for d in (1, 2)]
    check(values == [3, 4])
    print("8-vertex example: domination weights", *values)


def scores(n, arcs, target, test_predecessor):
    """Optimize T and the omitted vertices independently, for each fixed S."""
    pred = [0] * n
    for a, b in arcs:
        pred[b] |= 1 << a
    full = (1 << n) - 1
    best = count = 0
    for s in range(full + 1):
        rest = full ^ s
        score = eligible = 0
        while rest:
            bit = rest & -rest
            rest ^= bit
            v = bit.bit_length() - 1
            deg = (s & pred[v]).bit_count()
            score += max(1, deg)
            if deg:
                eligible |= bit
        best = max(best, score)
        if score == target:
            count += 1
            if test_predecessor:
                previous = (s >> 1) | ((s & 1) << (n - 1))
                check(eligible & previous == 0)
    check(best == target)
    return count


def tournaments():
    for t in range(5, 9):
        n = 2 * t + 1
        k = t * (t + 1) // 2 + 1
        base = [(i, (i + d) % n) for i in range(n) for d in range(1, t + 1)]
        more = base + [(2, 1), (1, 0)]
        c = scores(n, base, k, True)
        cp = scores(n, more, k, False)
        for arcs in (base, more):
            # Check every cross-entry on the proposed lower-bound menus.
            def ok(e, f):
                return e == f or e[1] == f[0]

            plain = [(e, e) for e in base if 1 <= e[0] <= t < e[1]]
            plain.append(((n - 1, 0), (0, 1)))
            check(len(plain) == k)
            check(all(ok(e, g) == (i == j)
                      for i, (e, _) in enumerate(plain) for j, (_, g) in enumerate(plain)))
            check(all((ok(e, f) and e[1] != f[0]) == (i == j)
                      for i, e in enumerate(arcs) for j, f in enumerate(arcs)))
        check(upper(k) == len(more) + 1)
        check(all(2 * r + 4 + (r * r) // 4 - t * r <= 2 for r in range(1, n + 1)))
        print(f"t={t}: base/augmented maximizing S counts {c}/{cp}, "
              f"plain={k}, augmented witness={len(more)}, upper={upper(k)}")


def capacity():
    checks = 0
    for n in range(2, 8):
        for k in (3, 4, 9):
            for c in ([k] * n, [k + i for i in range(n)]):
                for flip in (False, True):
                    for named in (False, True):
                        menu = []
                        pairs = list(product(range(n), repeat=2)) if named else (
                            list(combinations(range(n), 2)) + [(n - 1, n - 1)])
                        for i, j in pairs:
                            x, h = [0] * n, [0] * n
                            x[i] += k - 1
                            x[j] += 1
                            h[i] += 1
                            h[j] += 1
                            r = [0] * n
                            if flip:
                                x = [v - a for v, a in zip(c, x)]
                                h, r = r, h
                            check(sum(x) == (sum(c) - k if flip else k))
                            check(all(a + b <= v for a, b, v in zip(h, r, c)))
                            menu.append((x, n if i == j else i, h, r, j))
                        check(len(menu) == (n * n if named else n * (n - 1) // 2 + 1))
                        for i, (x, name, _, _, _) in enumerate(menu):
                            for j, (_, _, h, r, ban) in enumerate(menu):
                                passes = all(a <= u <= v - b for a, u, v, b in zip(h, x, c, r))
                                check((passes and (not named or name != ban)) == (i == j))
                        checks += 1
    print("capacity witness menus:", checks)


if __name__ == "__main__":
    matrices()
    tournaments()
    capacity()
    print("OK")
