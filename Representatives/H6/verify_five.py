"""Exhaustive 5-column check. Python 3.10+, no packages, no solver.
Coordinates (a,b,a+b,c,a+c) are 0,1,2,3,4. The bit masks in a neighborhood
are indexed by the lexicographically sorted list of all 70 outer profiles.

Run: python -B verify_five.py
"""
from functools import cache
from itertools import combinations, permutations, product
import json


def ensure(value, message):
    if not value:
        raise AssertionError(message)


I = range(5)
ZERO = (0,) * 5
TRITS = tuple(product(range(3), repeat=5))
EDGES = [(1, 2), (3, 4)] + [(0, i, j) for i in (1, 2) for j in (3, 4)]
# A type consists of its nonempty marked subset and the full set it answers.
TYPES = sorted((m, e) for e in EDGES
               for k in range(1, len(e) + 1) for m in combinations(e, k))
PERMS = [(0,) + p for p in permutations(range(1, 5))
         if {tuple(sorted(p[i-1] for i in e)) for e in EDGES[:2]} == set(EDGES[:2])]
ensure(len(TYPES) == 34 and len(PERMS) == 8, "unexpected incidence data")


def permute(d, p):
    return tuple(d[p.index(i)] for i in I)


def action(p):
    return tuple(TYPES.index(tuple(tuple(sorted(p[i] for i in s)) for s in pair))
                 for pair in TYPES)


def le(x, y):
    return all(a <= b for a, b in zip(x, y))


def add(x, e):
    return tuple(min(2, a + (j in e)) for j, a in enumerate(x))


def profiles():
    a = {ZERO}
    for e in EDGES:
        b = {add(x, e) for x in a}
        a |= b | {add(x, e) for x in b}
    return sorted(a)


P = profiles()
ensure(len(P) == 70, "outer profiles")
N = {x: sum(1 << i for i, y in enumerate(P)
            if all(a + b >= 2 for a, b in zip(x, y))) for x in TRITS}


def extensions(x):
    # Every actual full profile >= x dominates at least one listed profile.
    out = []
    for y in sorted(P, key=sum):
        if le(x, y) and not any(le(z, y) for z in out):
            out.append(y)
    return out


EXT = {x: extensions(x) for x in TRITS}


def tight_only(intervals):
    # If [v,z] lies inside [l,u], replace the latter by the former.
    # Every split into a genuine outer support Y continues to work.
    keep = []
    for l, u in sorted(set(intervals), key=lambda t: ((t[1] ^ t[0]).bit_count(), t)):
        if not any((v | l) == v and (z | u) == u for v, z in keep):
            keep.append((l, u))
    return keep


def graph(intervals):
    # Distinguishing two genuine active rows requires this edge.
    return [sum(1 << i for i, (v, z) in enumerate(intervals)
                if (l & ~z) or (v & ~u)) for l, u in intervals]


def find_clique(neighbors, size):
    def search(vertices, need):
        if need == 0:
            return []
        if vertices.bit_count() < need:
            return None
        # Partition remaining vertices into independent sets.
        blocks = []
        while vertices:
            pool = vertices
            block = 0
            while pool:
                bit = pool & -pool
                i = bit.bit_length() - 1
                pool ^= bit
                pool &= ~neighbors[i]
                vertices ^= bit
                block |= bit
            blocks.append(block)
        left = sum(blocks)  # bitsets are disjoint
        # Every clique uses at most one vertex from each block.
        while len(blocks) >= need:
            block = blocks.pop()
            while block:
                bit = block & -block
                block ^= bit
                i = bit.bit_length() - 1
                left ^= bit
                rest = search(left & neighbors[i], need - 1)
                if rest is not None:
                    return [i] + rest
        return None
    return search((1 << len(neighbors)) - 1, size)


def bits(x):
    while x:
        bit = x & -x
        yield bit
        x ^= bit


def certify(intervals, layout):
    # The returned count records every node, including terminal nodes.
    # Rows with an empty possible neighborhood cannot be active.
    if len(intervals) < 28 or len({l for l, u in intervals}) < 28:
        return 1
    if len({u for l, u in intervals}) < 28:
        return 1
    clique = find_clique(graph(intervals), 28)
    if clique is None:
        return 1
    gaps = [intervals[i][1] ^ intervals[i][0] for i in clique]
    union = 0
    for mask in gaps:
        union |= mask
    ensure(union, ("unresolved relaxation", layout, clique))
    q = max(bits(union), key=lambda b: (sum(bool(b & mask) for mask in gaps),
                                       sum(bool(b & (l ^ u)) for l, u in intervals), b))
    # q occurs: discard intervals for which q would be ambiguous.
    yes = [(l, u) for l, u in intervals if not q & (l ^ u)]
    # q absent: delete the bit. Drop l=0, since l restricted to Y is exact.
    no = tight_only((l & ~q, u & ~q) for l, u in intervals if l & ~q)
    return 1 + certify(yes, layout) + certify(no, layout)


@cache
def transition(state, i):
    lo, raw = state
    m, e = TYPES[i]
    return add(lo, m), add(raw, e)


@cache
def labelled(d, index=0):
    # Independent count by assigning multiplicities to the 34 types.
    if index == len(TYPES):
        return int(not any(d))
    m, e = TYPES[index]
    return sum(labelled(tuple(x - k * (j in m) for j, x in enumerate(d)), index + 1)
               for k in range(1 + min(d[j] for j in m)))


def run(d):
    G = [action(p) for p in PERMS if permute(d, p) == d]
    counts = dict(degrees=''.join(map(str, d)), orbit_size=8 // len(G),
                  labelled=0, layouts=0, split_layouts=0, nodes=0, max_nodes=0)

    @cache
    def endpoints(state):
        lo, raw = state
        lo = tuple(a + 2 - t for a, t in zip(lo, d))
        hi = tuple(max(a, b) for a, b in zip(lo, raw))
        return [(N[lo], N[t]) for t in EXT[hi]]

    def visit(rem, layout, states):
        # Generate a sorted multiset. Its next type must mark the least
        # coordinate still needing marks. Repetition is allowed.
        j = next((i for i in I if rem[i]), None)
        if j is not None:
            for i in range(layout[-1] if layout else 0, len(TYPES)):
                m, e = TYPES[i]
                if min(m) != j or any(not rem[k] for k in m):
                    continue
                t = tuple(x - (k in m) for k, x in enumerate(rem))
                new = states | {transition(v, i) for v in states}
                visit(t, layout + (i,), new)
            return
        orbit = {tuple(sorted(g[i] for i in layout)) for g in G}
        if min(orbit) != layout:
            return
        counts['labelled'] += len(orbit)
        counts['layouts'] += 1
        intervals = tight_only(p for state in states for p in endpoints(state))
        n = certify(intervals, (d, layout))
        counts['split_layouts'] += int(n > 1)
        counts['nodes'] += n
        counts['max_nodes'] = max(counts['max_nodes'], n)

    visit(d, (), {(ZERO, ZERO)})
    ensure(counts['labelled'] == labelled(d), ('orbit coverage', counts))
    endpoints.cache_clear()
    return counts


def obstacle():
    # This is only a counterexample to the unrestricted switch-box method.
    units = [('1', '12'), ('2', '12'), ('2', '12'), ('34', '34'),
             ('3', '013'), ('1', '014'), ('04', '014'), ('0', '024')]
    units = [(tuple(map(int, a)), tuple(map(int, b))) for a, b in units]
    switches = [28, 232, 31, 76, 84, 124, 192, 33, 20, 24, 87, 80, 23, 79,
                72, 120, 9, 128, 32, 231, 16, 15, 71, 4, 7, 0, 239, 255]
    ensure(len(switches) == 28 and all(t in TYPES for t in units), 'witness')
    ensure(all(sum(j in m for m, e in units) == 2 for j in I), 'witness degrees')
    boxes = []
    for s in switches:
        rows = [unit for i, unit in enumerate(units) if (s >> i) & 1]
        boxes.append([tuple(min(2, sum(j in p[k] for p in rows)) for j in I)
                      for k in (0, 1)])
    for (l, u), (v, z) in combinations(boxes, 2):
        ensure(not le(l, z) or not le(v, u), 'boxes overlap')


def main():
    obstacle()
    totals = dict(layouts=0, labelled_all_degrees=0, split_layouts=0, nodes=0, max_nodes=0)
    for d in product((1, 2), repeat=5):
        if d != min(permute(d, p) for p in PERMS):
            continue
        c = run(d)
        print(json.dumps(c), flush=True)
        for key in ('layouts', 'split_layouts', 'nodes'):
            totals[key] += c[key]
        totals['labelled_all_degrees'] += c['labelled'] * c['orbit_size']
        totals['max_nodes'] = max(totals['max_nodes'], c['max_nodes'])
    print(json.dumps(dict(ok=True, profiles=len(P), types=len(TYPES),
                          disjoint_relaxed_boxes=28, **totals)), flush=True)


if __name__ == '__main__':
    main()
