"""Small direct checks for Volume I, §§4,7. Standard library only."""
from itertools import product, combinations
from fractions import Fraction as Q
from collections import defaultdict
import math


def subs(xs):
    xs = tuple(xs)
    for t in range(len(xs) + 1):
        yield from combinations(xs, t)


def bit_indices(mask):
    while mask:
        yield (mask & -mask).bit_length() - 1
        mask &= mask - 1


def cases_tree():
    endpoints = [(0, 0), (1, 0), (1, 1), (0, 1)]

    def actual(s):
        leaves = []
        for side in ("A", "B"):
            leaves.append({(v, b): ((side, v, b), {(side, "vertex", v), (side, "bit", b)}, 0)
                           for v, b in product(range(2), repeat=2)})
        for side, node in (("A", "C"), ("B", "D")):
            leaf = {}
            for e, z, a in product(range(4), range(2), range(3)):
                slot = (node, e, z, a) if a else ("s", e, z if node == "C" else 1 ^ z ^ s[e])
                leaf[e, z, a] = (slot, {(side, "group", e), (side, "bit", 1 - z)}, a)
            leaves.append(leaf)
        demands = [{("A", "group", e), ("B", "group", e), ("A", "vertex", u),
                    ("B", "vertex", v), ("A", "bit", 0), ("A", "bit", 1),
                    ("B", "bit", 0), ("B", "bit", 1)}
                   for e, (u, v) in enumerate(endpoints)]
        for edges in product(*leaves):
            physical = [d[k] for d, k in zip(leaves, edges)]
            slots, labels, names = zip(*physical)
            if len(set(slots)) != 4:
                continue
            supplied = set.union(*labels)
            passed = sum(1 << (3 * e + j) for e, dem in enumerate(demands) if dem <= supplied
                         for j in range(3) if not j or j not in names)
            yield edges, passed

    def local(rows):
        # Any one row meeting a failed-name demand also meets no failure.
        # Keep all singletons or pairs covering the three tests, dominated or not.
        sets = set()
        for k in (1, 2):
            for chosen in combinations(rows, k):
                cov = 0
                for _, ans in chosen:
                    cov |= ans
                if cov.bit_count() != 3:
                    continue
                A, B, C, D = zip(*(row for row, _ in chosen))
                sets.add((sum(1 << (2 * i + b) for i, b in set(A)),
                          sum(1 << (2 * i + b) for i, b in set(B)),
                          len(set(C)), len(set(zip(A, C))), len(set(D)), len(set(zip(B, D))), k))
        return sets

    zero = dict(actual((0,) * 4))
    n_bij = n_cases = 0
    panel = []
    for s in product(range(2), repeat=4):
        rows = dict(actual(s))
        assert len(rows) == len(zero) == 9088
        grouped = defaultdict(list)
        for (a, b, c, d), ans in rows.items():
            for k in (0, 1):
                changed = [a, b, c, d]
                v, x = changed[k]
                e, z, m = changed[2+k]
                changed[k] = v, x ^ s[e]
                changed[2+k] = e, z ^ s[e], m
                assert zero[tuple(changed)] == ans
                n_bij += 1
            if ans:
                e = (ans.bit_length() - 1) // 3
                assert (ans >> (3 * e)) << (3 * e) == ans
                grouped[e].append(((a, b, c, d), ans))
        # C, D and their parents carry e in every useful row, hence disjoint by e.
        dp = {(0,)*7}
        for e in range(4):
            assert len(grouped[e]) == 34
            options = local(grouped[e])
            dp = {(u | a, v | b, l + c, p + ac, r + d, q + bd, k + j)
                  for u, v, l, p, r, q, k in dp for a, b, c, ac, d, bd, j in options}
        costs = sorted({(k, a.bit_count(), b.bit_count(), c, ac, d, bd)
                        for a, b, c, ac, d, bd, k in dp})
        def brute(caps):
            return next((k for k, a, b, c, ac, d, bd in costs if
                         a <= caps[0] and b <= caps[1] and c <= caps[2] and
                         ac <= caps[3] and d <= caps[4] and bd <= caps[5]), math.inf)
        for caps in product(range(2, 5), range(2, 5), *[range(4, 9)]*4):
            a, b, c, ac, d, bd = caps
            delta = int(a == b == 2 and sum(s) % 2)
            expected = 4 + delta if min(c, ac) + min(d, bd) >= 8 + delta else math.inf
            assert brute(caps) == expected
            n_cases += 1
        if s in [(0,)*4, (1, 0, 0, 0)]:
            panel.append([brute(caps) for caps in [
                (2,2,4,4,4,4), (2,2,5,4,4,4), (2,2,5,5,4,4), (3,2,4,4,4,4),
                (2,2,4.5,4.5,4.5,4.5)]])
    print("tree: integer budget/sign instances", n_cases, "row/side comparisons", n_bij, "examples", panel)


def rank2(rows):
    pivots = {}
    for x in rows:
        while x:
            v = x.bit_length()
            if v not in pivots:
                pivots[v] = x
                break
            x ^= pivots[v]
    return len(pivots)


def cases_ladder():
    total = 0
    for n in [2, 3, 4, 5, 10]:
        # Physical edge order U, D, V.
        edges = [(2*i+j, 2*i+2+j) for j in range(2) for i in range(n)]
        edges += [(2*i, 2*i+1) for i in range(n+1)]
        pairs = [(1 << v) | (1 << w) for v, w in edges]
        def match(vertices, used):
            if not vertices:
                yield used
                return
            v = vertices & -vertices
            for i, p in enumerate(pairs):
                if p & v and p & vertices == p:
                    yield from match(vertices ^ p, used | (1 << i))
        W = sorted(match((1 << (2*n+2))-1, 0), key=lambda x: tuple((x >> j) & 1 for j in range(n)))
        allw = (1 << len(W))-1
        full = (1 << (n-1))-1
        services = [(x | (x >> 1)) & full for x in W]
        gaps = [full ^ u for u in services]
        masks = [sum(1 << i for i, s in enumerate(services) if p & s == p) for p in range(full+1)]
        alt = masks[full]
        assert alt.bit_count() == 2
        survive = [sum(1 << i for i, x in enumerate(W) if not x & (1 << j)) for j in range(len(edges))]
        def surviving(f):
            s = allw
            for j in bit_indices(f):
                s &= survive[j]
            return s
        def mandatory(f):
            pins = {i:0 for i in range(n) if f & ((1 << i) | (1 << (n+i)))}
            for i, pos in [(0, 2*n), (n-1, 3*n)]:
                if f & (1 << pos):
                    if i in pins:
                        return 0
                    pins[i] = 1
            if not pins:
                return 0
            fixed = sorted(pins.items())
            windows = []
            for (a, x), (b, y) in zip(fixed, fixed[1:]):
                if (x ^ y) != (b-a)%2:
                    windows.append([1 << j for j in range(a+x, b, 2) if not f & (1 << (2*n+1+j))])
            sets = {sum(g) for g in product(*windows)}
            return sum(1 << i for i, x in enumerate(W) if gaps[i] in sets and
                       all((x >> j) & 1 == b for j,b in fixed))
        if n < 10:
            cache = {}
            for f in range(1 << len(edges)):
                alive = surviving(f)
                if alive not in cache:
                    passing = [ms & alive for ms in masks]
                    must = 0
                    for p in passing:
                        if p.bit_count() == 1:
                            must |= p
                    assert all(not p or p & must or p & alt == alt for p in passing)
                    assert rank2(masks + passing) == len(W)-1 + ((alive & alt).bit_count() == 1)
                    cache[alive] = must
                assert mandatory(f) == cache[alive]
                total += 1
        else:
            fs = [0] + [(1 << (n+j)) | (1 << (j+1)) for j in range(n-1)]
            passed = [s & surviving(f) for f in fs for s in masks]
            lex = {p & -p for p in passed if p}
            forced = {p for p in passed if p.bit_count() == 1}
            assert not any(p & alt for p in forced)
            assert all(not p or p & alt == alt or any(x & p for x in forced) for p in passed)
            print("ladder: all one-name deletion sets for n=2..5", total,
                  "n=10: rows, scenarios, feasible, minimum, lex, GF(2) rank",
                  len(W), len(passed), sum(bool(p) for p in passed), len(forced)+1, len(lex), rank2(passed))


def cases_binary():
    checks = samples = 0
    n = 2
    rows = range(1 << n)
    families = range(1, 1 << len(rows))
    def fixed(r):
        return {j: b for j,b in product(range(n), range(2))
                if all(x >> j & 1 == b for x in bit_indices(r))}
    pin = {r: fixed(r) for r in families}
    cube = {r: sum(1 << x for x in rows if all(x >> i & 1 == b for i,b in pin[r].items())) for r in families}
    proj = {(s, L): len({x & L for x in bit_indices(s)}) for s in families for L in rows}
    def colorings(E, L):
        parts = []
        def solve(i):
            if i == len(E):
                yield tuple(map(tuple, parts))
                return
            r = E[i]
            for part in parts:
                if all(not any(pin[f].get(j,b) != b for j,b in pin[r].items() if L & (1 << j))
                       for f in part):
                    part.append(r)
                    yield from solve(i+1)
                    part.pop()
            parts.append([r])
            yield from solve(i+1)
            parts.pop()
        yield from solve(0)
    for E in subs(families):
        if not E:
            continue
        H = 0
        for r in E:
            H |= r
        # At n=2 the joint pair is already a whole row.
        if any(r != H & cube[r] for r in E):
            continue
        samples += 1
        complete = [s for s in families if s & H == s and all(s & r for r in E)]
        tau = min(map(int.bit_count, complete))
        pools = [c for c in set(cube.values()) if all(c & r for r in E)]
        assert all(any(s & c == s and s.bit_count() == tau for s in complete) for c in pools)
        assert min(sum(proj[c, 1 << j] for j in range(n)) for c in pools) == n + sum(
            len({pin[r][j] for r in E if j in pin[r]}) == 2 for j in range(n))
        for L in rows:
            color = [(len(P), sum(min(map(len, colorings(C, 3))) for C in P)) for P in colorings(E, L)]
            for b in range(0, (1 << L.bit_count())+1):
                direct = min((s.bit_count() for s in complete if proj[s,L] <= b), default=math.inf)
                formula = min((k for j,k in color if j <= b), default=math.inf)
                assert direct == formula
                checks += 1
    print("two-bit families passing recognition", samples, "projection checks", checks)


def cases_moments():
    tests = count = 0
    for n in range(1, 5):
        W = range(1 << n)
        for extra in subs(s for s in W if s.bit_count() >= 2):
            F = {0, *(1 << i for i in range(n)), *extra}
            if any(a & (a-1) not in F or any(a ^ (1 << i) not in F for i in bit_indices(a)) for a in F):
                continue
            count += 1
            for k in range(1, n+1):
                colors = next((c for c in product(range(k), repeat=n)
                               if all(len({c[i] for i in bit_indices(a)}) == a.bit_count() for a in F)), None)
                if colors:
                    break
            q = Q(1, len(F)+2)
            u = {}
            for a in sorted(F, reverse=True):
                u[a] = q**a.bit_count() - sum(v for b,v in u.items() if a & b == a)
                assert u[a] > 0
            for rho in {Q(1,5), Q(1,4), Q(1,3), Q(1,2), Q(2,3)}:
                def product_weight(p, t, m):
                    return p**t * (1-p)**(m-t)
                eps = min(product_weight(rho,i,k) / product_weight(q,i,k) for i in range(k+1))/2
                weights = defaultdict(Q)
                for D in range(1 << k):
                    S = sum(1 << i for i in range(n) if D >> colors[i] & 1)
                    weights[S] += product_weight(rho,D.bit_count(),k) - eps * product_weight(q,D.bit_count(),k)
                for a in F:
                    weights[a] += eps * u[a]
                assert all(v > 0 for v in weights.values()) and set(weights) >= F and len(weights) <= len(F)+2**k
                # Direct comparisons for every test (A,B), including B nonempty.
                original = [product_weight(rho,s.bit_count(),n) for s in W]
                for X in F:
                    for inds in subs(bit_indices(X)):
                        A = sum(1 << i for i in inds)
                        assert sum(original[s] for s in W if s & X == A) == sum(
                            v for s,v in weights.items() if s & X == A)
                        tests += 1
    print("downsets with all singletons n=1..4", count, "signed prescriptions (five densities)", tests)


if __name__ == "__main__":
    cases_tree()
    cases_ladder()
    cases_binary()
    cases_moments()
