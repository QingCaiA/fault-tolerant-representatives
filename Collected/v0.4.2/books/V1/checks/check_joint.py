"""Independent finite checks for the local-budget and exact-total chapters.

Run with Python 3.10+ using the standard library. No input files are needed.
The general statements in the manuscript are proved on paper.
"""
from collections import defaultdict
from itertools import product


def require(condition):
    if not condition:
        raise AssertionError("finite check failed")


def rectangle():
    # A left word has (h,t,r) bits in (h,r) order because t=0, plus
    # the trigger bit. A right word has the two bits of i plus a trigger.
    tasks = [(i, j) for i in range(3) for j in range(2)] + [None]
    scenarios = list(product(tasks, [False, True]))
    targets = (1 << 13) - 1  # the last entry, failed star, is impossible

    def serves(left, right, task, failed):
        if failed and (left[-1] or right[-1]):
            return False
        if task is None:
            return left[-1] and right[-1]
        i, j = task
        return right[:2] == divmod(i, 2) and all(
            left[2*h + (b ^ j)] == b for h, b in enumerate(right[:2])
        )

    dp = {(0, 0): 0}
    for left in product(range(2), repeat=5):
        masks = set()
        for right in product(range(2), repeat=3):
            mask = sum(1 << pos for pos, e in enumerate(scenarios)
                       if serves(left, right, *e))
            require(mask & ~targets == 0)
            if mask:
                masks.add(mask)
        # Cost at a fixed left choice, then combine distinct choices.
        costs = {0: 0}
        for mask in masks:
            for used, cost in list(costs.items()):
                costs[used | mask] = min(costs.get(used | mask, 99), cost + 1)
        for (used, slots), count in list(dp.items()):
            if slots == 4:
                continue
            for mask, cost in costs.items():
                if mask:
                    key = used | mask, slots + 1
                    dp[key] = min(dp.get(key, 99), count + cost)
    values = [min((cost for (mask, slots), cost in dp.items()
                   if mask == targets and slots <= limit), default=None)
              for limit in [2, 3, 4]]
    require(values == [None, 7, 4])
    print("Rectangle, 2 / 3 / 4 left slots:", values)


def four_centers():
    endpoints = [(0, 0), (1, 0), (1, 1), (0, 1)]
    vertices = list(product(range(2), repeat=2))
    groups = list(product(range(4), range(2), range(3)))

    def response(row, switch):
        (u, x), (v, y), (e, z, a), (f, w, b) = row
        # Mode 0 goes to a shared slot. All other slots are private
        # or in the disjoint endpoint part of the resource graph.
        if not (a or b) and (e, z) == (f, 1 ^ w ^ (switch and f == 0)):
            return None
        if e != f or (u, v) != endpoints[e] or x == 1-z or y == 1-w:
            return ()
        return tuple((e, fault) for fault in range(3)
                     if not fault or fault not in (a, b))

    def flip(row, left):
        r = list(row)
        i = 0 if left else 1
        v, x = r[i]
        e, z, a = r[2+i]
        if e == 0:
            r[i], r[2+i] = (v, x ^ 1), (e, z ^ 1, a)
        return tuple(r)

    for switch in [False, True]:
        useful = defaultdict(list)
        counts = defaultdict(int)
        for row in product(vertices, vertices, groups, groups):
            ans = response(row, switch)
            for side in (False, True):
                other = flip(row, side)
                require(flip(other, side) == row)
                require(response(other, not switch) == ans)
            if ans:
                for e in ans:
                    counts[e] += 1
                useful[ans[0][0]].append((row, {f for _, f in ans}))
        require(all([counts[e, i] for i in range(3)] == [34, 14, 14]
                    for e in range(4)))
        # With at most five rows for four groups, one group can have
        # a pair, the others must each have an unnamed singleton.
        options = []
        for e in range(4):
            rows = useful[e]
            choices = [[r] for r, f in rows if len(f) == 3]
            choices.extend([r, s] for i, (r, f) in enumerate(rows)
                           for s, g in rows[:i] if len(f | g) == 3)
            options.append(choices)
        minima = [None] * 4
        limits = [(2, 2, 4, 4, 4, 4), (2, 2, 5, 4, 4, 4),
                  (2, 2, 5, 5, 4, 4), (3, 2, 4, 4, 4, 4)]
        singles = [[c for c in part if len(c) == 1] for part in options]
        for extra in range(4):
            parts = singles.copy()
            parts[extra] = options[extra]
            for choice in product(*parts):
                table = sum(choice, [])
                sizes = [len({tuple(r[i] for i in block) for r in table})
                         for block in [(0,), (1,), (2,), (0, 2), (3,), (1, 3)]]
                for j, limit in enumerate(limits):
                    if all(a <= b for a, b in zip(sizes, limit)):
                        minima[j] = min(minima[j] or 99, len(table))
        require(minima == ([None, None, 5, 4] if switch else [4, 4, 4, 4]))
        print("Four centers, sign on first group", int(switch),
              "minimum through five rows:", minima)


def ladder(n=10):
    # Enumerate original perfect matchings directly, without using the
    # binary decoding rule to decide whether a partial matching extends.
    vertices = set(product(range(2), range(1, n+2)))

    def complete(free, edges):
        if not free:
            yield edges
            return
        row, i = v = min(free)
        for u, name in [((1-row, i), ("V", i)),
                        ((row, i+1), ("UD"[row], i))]:
            if u in free:
                yield from complete(free - {v, u}, edges | {name})

    data = {}
    for edges in complete(vertices, set()):
        word = tuple(int(("U", j) in edges) for j in range(1, n+1))
        require(word not in data)
        services = sum(1 << (j-1) for j in range(1, n)
                       if ("U", j) in edges or ("U", j+1) in edges)
        failed = {j for j in range(1, n)
                  if ("D", j) in edges or ("U", j+1) in edges}
        data[word] = services, failed
    first, forced, classes = set(), set(), set()
    classes.update((s, tuple(sorted(f))) for s, f in data.values())
    full = (1 << (n-1)) - 1
    phases = {x for x, (s, _) in data.items() if s == full}
    count = 0
    cases = []
    for f, p in product(range(n), range(full+1)):
        ans = {x for x, (s, bad) in data.items() if f not in bad and p & s == p}
        if ans:
            count += 1
            first.add(min(ans))
            if len(ans) == 1:
                forced.update(ans)
            cases.append(ans)
    require(not forced & phases and len(phases) == 2)
    require(all((forced | {phase}) & a for phase in phases for a in cases))
    # Without failure, recover each original exact service count by
    # subtracting the already recovered masses of its strict supersets.
    exact = {}
    for p in range(full, -1, -1):
        total = sum(p & s == p for s, _ in data.values())
        exact[p] = total - sum(v for s, v in exact.items() if s & p == p)
    require(exact[full] == 2 and max(exact[p] for p in range(full)) == 1)
    sizes = (len(data), count, len(first), len(forced)+1, len(classes))
    require(sizes == (144, 2816, 143, 10, 143))
    print("Ladder, matchings / feasible / lex / minimum / exact totals:", sizes)


if __name__ == "__main__":
    rectangle()
    four_centers()
    ladder()
