"""Finite checks for 平方下界.md. Python 3.10+, no dependencies.

The big names are kept as complements of one slot in one side.
The cross-pair names are implicit: an opposite-side pair has a name
iff neither direction satisfies forward(). No controller is searched.
"""
from collections import defaultdict
from dataclasses import dataclass
from itertools import product
from math import gcd
import json

CHECK = ("*", 0)
ABC = range(3)


@dataclass(frozen=True, slots=True)
class Kind:
    t: int
    role: tuple
    a: int
    b: int
    z: tuple


def labels(i, k):
    return [(x, c, v) for x, c, v in product(range(2), repeat=3)
            if c + x <= 1 and (i or c == 0) and (i != k-1 or c+x == 1)]


def forward(u, v, m, n):
    if v.t != (u.t+1) % 4 or v.a != u.b:
        return False
    if u.role == CHECK:
        return True
    if v.role == CHECK:
        return v.z == (u.role, u.z)
    role, i = u.role
    if role not in ("X", "Y"):
        return True
    length, block = (m, "B") if role == "X" else (n, "C")
    x, c, _ = u.z
    if v.role == u.role:
        return v.z[2] == c
    if v.role == (role, (i+1) % length):
        return v.z[0] == x and (i == length-1 or v.z[2] == c+x)
    if v.role == (block, i):
        return v.z == (x,)
    return True


def check_clock(k):
    # A full set of current labels, one per position, has a successor
    # iff every target position admits at least one label. Test this
    # directly from the constraints on all pairs of adjacent positions.
    # Current v is ignored by all transitions, so choose v=0.
    local = [labels(i, k) for i in range(k)]
    old = [[Kind(0, ("X", i), 0, 0, z) for z in options if z[2] == 0]
           for i, options in enumerate(local)]
    new = [[Kind(1, ("X", i), 0, 0, z) for z in options]
           for i, options in enumerate(local)]
    total = admitted = 0
    for previous in product(*old):
        total += 1
        nxt = [[v for v in part if all(forward(u, v, k, k) for u in previous)]
               for part in new]
        if not all(nxt):
            continue
        admitted += 1
        bits = [u.z[0] for u in previous]
        assert sum(bits) == 1
        for i in range(k):
            assert previous[i].z[1] == sum(bits[:i])
            assert {v.z[0] for v in nxt[i]} == {bits[i-1]}
            assert {v.z[2] for v in nxt[i]} == {previous[i].z[1]}
    assert admitted == k
    return [total, admitted]


def check_sync():
    # Even different source keys can be asked (possibly by different bans)
    # to reach (*,g), where g differs from both input labels. The two
    # resulting rows have the same physical input at the left station.
    for a, b in product(ABC, repeat=2):
        g = next(c for c in ABC if c not in (a, b))
        for t in range(4):
            for h in (a, b):
                for sender in ABC:
                    src = Kind(t, ("H", 0), h, sender, ())
                    for u, f in product(range(4), ABC):
                        dst = Kind(u, CHECK, f, g, (src.role, src.z))
                        assert not forward(dst, src, 3, 5)
                        assert forward(src, dst, 3, 5) == (
                            u == (t+1) % 4 and f == sender)


def build(m, n):
    data = {}
    for k, role, block in [(m, "X", "B"), (n, "Y", "C")]:
        for i in range(k):
            data[role, i] = labels(i, k)
            data[block, i] = [(0,), (1,)]
    for i in range(m):
        data["H", i] = [()]
    data[CHECK] = [(r, z) for r, options in data.items() for z in options]
    menu = {}
    for r, options in data.items():
        name, k = r
        for t, a, b, z in product(range(4), ABC, ABC, options):
            kind = Kind(t, r, a, b, z)
            if name == "H":
                codes = [("P", k)] + [("Q", j) for j in range(n)]
            elif name == "B":
                codes = [("P" if z[0] else "F", k)]
            elif name == "C":
                codes = [("G" if z[0] else "Q", k)]
            else:
                codes = [r]
            menu[kind] = [(b, code) for code in codes]
    return data, menu


def deploy(m, n):
    assert m >= 3 and n >= 3 and m % 2 and n % 2 and gcd(m, n) == 1
    data, menu = build(m, n)
    d = 72*(9*m+8*n-8)
    p = 4*m*n
    N = d+36*m*n
    assert len(menu) == d and sum(map(len, menu.values())) == N
    # Joint variant: allowed first bits encoded by 1=zero, 2=one, 3=both.
    alpha = Kind(0, ("H", 0), 0, 0, ())
    beta = Kind(0, ("X", 0), 0, 0, (1, 0, 0))
    assert len(menu[beta]) == 1
    extra = (alpha, (0, ("T", 0)))
    raw = [(u, key) for u, keys in menu.items() for key in keys] + [extra]
    assert len(set(raw)) == N+1  # raw station key + true bitmap is unique
    allowed = {row: 2 if row == extra else 1 if row[0] == beta else 3
               for row in raw}
    common = 3
    for row in raw:
        assert allowed[row] > 0
        if row != extra:
            common &= allowed[row]
    assert common == 1 and not (common & allowed[extra])
    # Accounting by private names. Each class survives, sums and minimum 1
    # agree; all other histories are unions of complete classes.
    old_total, new_total = defaultdict(int), defaultdict(int)
    for u, key in raw:
        old_total[u] += 1
        if (u, key) != extra:
            new_total[u] += 1 + int(u == alpha and key == menu[u][0])
    assert old_total == new_total and len(new_total) == d
    slots = set(product(data, ABC))
    assert len(slots) >= 3
    for t in range(4):
        assert {(u.role, u.b) for u in menu if u.t == t} == slots

    def day(s):
        # (role, outgoing mark) -> indexed responses at the prescribed t.
        i, j = (s-1) % m, (s-1) % n
        by_key = defaultdict(list)
        by_target = {}
        for r, options in data.items():
            role, k = r
            if role in ("X", "Y"):
                length = m if role == "X" else n
                zs = [(int(k == s % length), int(k > s % length),
                       int(k > (s-1) % length))]
            elif role == "B":
                zs = [(int(i == k),)]
            elif role == "C":
                zs = [(int(j == k),)]
            else:
                zs = options
            for a, b, z in product(ABC, ABC, zs):
                u = Kind(s % 4, r, a, b, z)
                key = (b, ("Q", j)) if role == "H" and k == i else menu[u][0]
                assert key in menu[u]
                by_key[key].append(u)
                by_target[r, a, b, z if r == CHECK else None] = u
        assert {(u.role, u.b) for u in by_target.values()} == slots
        assert len(by_key) == len(slots)
        return by_key, by_target

    # For each actual station key, produce one valid answer for each slot.
    # Every answer set is on one side. Each large ban misses a slot in it,
    # every other ban hits at most one kind there. Each source must agree
    # with every answer. No binding depends on the invisible prior action.
    required, seen_h = set(), set()
    pair_checks = key_checks = 0
    phase_states = set()
    current, _ = day(0)
    for s in range(p):
        i, j, t = (s-1) % m, (s-1) % n, s % 4
        phase_states.add((t, i, j))
        following, target = day(s+1)
        for key, group in current.items():
            b, _ = key
            u0 = group[0]
            check_label = (u0.role, u0.z) if u0.role != CHECK else data[CHECK][0]
            assert all(u.b == b and u.t == t for u in group)
            answers = [target[r, b, g, check_label if r == CHECK else None]
                       for r, g in slots]
            assert {(v.role, v.b) for v in answers} == slots
            assert all(v.t == (t+1) % 4 for v in answers)
            for u in group:
                assert all(forward(u, v, m, n) for v in answers)
                if u.role[0] == "H":
                    seen_h.add((u, key))
                pair_checks += len(answers)
            key_checks += 1
        # From any valid synchronous predecessor, test the forced blockers
        # against all ordinary alternatives, separately from day().
        for g in ABC:
            blockers = {(g, ("P", i))} | {(g, ("Q", ell))
                                          for ell in range(n) if ell != j}
            for a in ABC:
                u = Kind(t, ("H", i), a, g, ())
                remaining = set(menu[u]) - blockers
                assert remaining == {(g, ("Q", j))}
                required.add((u, next(iter(remaining))))
                for k in range(m):
                    if k != i:
                        v = Kind(t, ("H", k), a, g, ())
                        left = set(menu[v]) - blockers - remaining
                        assert left == {(g, ("P", k))}
                        required.add((v, next(iter(left))))
        current = following
    assert current == day(0)[0] and len(phase_states) == p
    assert required == seen_h == {row for row in raw
                                 if row != extra and row[0].role[0] == "H"}
    assert len(required) == 36*m*(n+1)
    return dict(m=m, n=n, d=d, support=N, joint_raw=N+1, period=p,
                required_H=len(required), phase_keys=key_checks,
                source_target_checks=pair_checks)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    check_sync()
    print(json.dumps(dict(clock={k: check_clock(k) for k in (3, 5, 7)},
                          cases=[deploy(3, 5), deploy(5, 7)]), indent=2))
