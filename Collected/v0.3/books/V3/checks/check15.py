"""Opening completion, Section 15. Python 3.11+, standard library.

Count assignments on the actual lists. Only the last three boards of a
body block share pools with one another. Sum the compulsory boards by
counting their remaining choices, without using a closed multiplicity
formula. This file reads no certificates and imports no companion code.
"""
from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import comb, prod

if not __debug__:
    raise RuntimeError("Use Python without -O")


def local(r, m):
    pools = [tuple((i, j) for j in range(3)) for i in range(r)]
    C = tuple(("C", j) for j in range(m))
    E = tuple(("E", j) for j in range(3))
    q = ("q", 0)
    boards = pools + [C + E, sum(pools, ()) + E, E + (q,)]

    def counts(removed=(), fixed=None):
        choices = [set(b).difference(removed) for b in boards]
        if fixed is not None:
            board, name = fixed
            choices[board].intersection_update((name,))
        result = Counter()
        for c, a, last in product(*choices[-3:]):
            taken = {c, a, last}
            if len(taken) != 3:
                continue
            ways = prod(len(b - taken) for b in choices[:-3])
            if ways:
                result[(int(last == q), int(c in C), int(a not in E))] += ways
        return result

    def split(table):
        return tuple(sum(n for (u, z, d), n in table.items() if u == i)
                     for i in range(2))

    full = counts()
    assert len(full) == 8
    A, B = split(full)
    assert A == 3**r * (6 * m * (r + 1) + 6 * (2 * r + 1))
    assert B == 3**r * (m * (2 * r + 3) + 3 * (2 * r + 2))
    edges = {}
    for i, board in enumerate(boards):
        for name in board:
            edges[i, name] = split(counts(fixed=(i, name)))
    holes = {x: split(counts(removed=(x,))) for x in set().union(*boards)}
    # Fix the doubled pool and the representatives of all pools. Permutation
    # symmetry of the original distribution makes these exact probe averages.
    ys = [[p[0] for p in pools] + [C[0], pools[0][1], last] for last in (E[0], q)]
    probes = [split(counts(removed=y)) for y in ys]
    scale = F(2, 3)**r / 2
    assert probes[1][1] == 0
    S, T, U = (x / (3**r * scale) for x in (*probes[0], probes[1][0]))
    assert (S, T, U) == (2 * (r * m - 1), r * m + r + m - 1, 3 * T)
    # Conversely, fix a current occupancy of each type and count all possible
    # disjoint histories in the two test classes.
    incidence = {}
    for u, z, d in full:
        occupied = [p[0] for p in pools] + list(E[:3 - u - z - d])
        if d:
            occupied.append(pools[0][1])
        if z:
            occupied.append(C[0])
        if u:
            occupied.append(q)
        free = counts(removed=occupied)
        incidence[u, z, d] = tuple(F(free[h, 1, 1], full[h, 1, 1]) / scale
                                    for h in (0, 1))
    return full, edges, holes, probes, incidence, scale


def body():
    small, large = local(2, 4), local(7, 3)
    blocks = (small, large, large)
    owners = ((0, 0, 0), (1, 0, 0), (0, 1, 0), (0, 0, 1))
    totals = [tuple(sum(n for key, n in b[0].items() if key[0] == u)
                    for u in (0, 1)) for b in blocks]

    def total(parts):
        return sum(prod(v[u] for u, v in zip(owner, parts)) for owner in owners)

    original = total(totals)
    denominator = original // 3**16
    assert denominator == 12829752 and original == denominator * 3**16
    averages = []
    for test in owners:
        parts = [b[3][h] for b, h in zip(blocks, test)]
        # Even in the other two blocks, a shared name used yesterday
        # cannot recur. This leaves only ordinary choices in all blocks.
        survivors = prod(pair[0] for pair in parts) if any(test) else total(parts)
        averages.append(F(survivors, original) / prod(b[5] for b in blocks))
    # Compare the fixed histories above with the dual sum over all 256 types.
    dual, lows, counter = [F(0)] * 4, [F(1)] * 4, 0
    for types in product(*(b[0] for b in blocks)):
        used = sum(t[0] for t in types)
        if used > 1:
            continue
        counter += 1
        fraction = F(prod(b[0][t] for b, t in zip(blocks, types)), original)
        values = []
        for i, test in enumerate(owners):
            w = 0 if i and used else prod(b[4][t][h] for b, t, h
                                         in zip(blocks, types, test))
            values.append(w)
            dual[i] += fraction * w
            if w and (not i or not values[0]):
                lows[i] = min(lows[i], w)
        assert bool(max(values)) == (used + types.count((0, 0, 0)) <= 1)
    assert counter == 256 and dual == averages
    assert lows == [F(1, x) for x in (588, 49, 84, 84)]
    assert [a * denominator for a in averages] == [76800, 62400, 50400, 50400]
    K = sum(a / c for a, c in zip(averages, lows))
    assert K == F(2361800, 534573)

    all_edges, all_pools, omitted = [], [], []
    for i, (full, edges, holes, _, _, _) in enumerate(blocks):
        def marginal(pair):
            parts = totals.copy()
            parts[i] = pair
            return F(total(parts), original)

        pool, board_mass, uses = Counter(), Counter(), Counter()
        for (board, name), n in edges.items():
            value = marginal(n)
            all_edges.append(value)
            pool[board, name[0]] += value
            board_mass[board] += value
            uses[name] += value
        assert all(x == 1 for x in board_mass.values())
        all_pools.extend(pool.values())
        for name, n in holes.items():
            if name[0] == "q":
                # For the one shared name the omission must be global.
                continue
            assert marginal(n) + uses[name] == 1
            omitted.append(marginal(n))
        r = len(board_mass) - 3
        u = pool[r + 2, "q"]
        z = pool[r, "C"]
        d = 1 - pool[r + 1, "E"]
        moments = [x * denominator for x in (u, z, d)]
        assert moments == ([2518776, 8811504, 8811504] if i == 0 else
                           [2362932, 7658388, 11398212])
    omitted.append(F(prod(n[0] for n in totals), original))
    eps = min(all_edges + omitted)
    eps_pool = min(all_pools + omitted + [1 - p for p in omitted])
    assert eps == F(13255, 356382) and eps_pool == F(13255, 118794)
    print("Section 15: 256 types and fixed histories agree, K =", K,
          "edge margin =", eps, "pool margin =", eps_pool)
    return K, eps, eps_pool


def tails(K, eps, eps_pool):
    for a, s, threshold, margin in [(17, 10, F(1, 10), eps), (14, 8, F(11, 100), eps_pool)]:
        counts = [comb(2 * a + 1, a + j) * comb(2 * s, s - j) * comb(a + j, j)
                  for j in range(s + 1)]
        p = F(sum(counts[:2]), sum(counts))
        mean = F(sum(j * v for j, v in enumerate(counts)), sum(counts))
        assert mean > 2 and p * K < min(threshold, margin)
        for value in ((a + mean) / (2 * a + 1), (s - mean) / (2 * s)):
            assert threshold < value < 1 - threshold
        if a == 14:
            assert p == F(946, 40455) and eps < p * K
        else:
            assert p == F(2483, 365893)
        print("Section 15:", 25 + a + s, "boards, p =", p, "pK =", p * K)
    # Starting value and uniform ratio bound in the dyadic estimate.
    assert 400 * 23328 * 54 * F(2, 3)**52 < F(36, 100)
    assert 2 * F(64, 54) * F(2, 3)**10 < 1


if __name__ == "__main__":
    tails(*body())
