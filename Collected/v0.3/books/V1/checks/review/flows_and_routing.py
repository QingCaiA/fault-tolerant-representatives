"""Independent finite checks for network.tex. Uses only Python's standard library."""
from itertools import combinations, permutations, product


def permutation_supports(menu, mark):
    """Visit actual supported permutations, without assuming a path description."""
    order = sorted(menu, key=lambda tail: len(menu[tail]))
    bits = {v: 1 << i for i, v in enumerate(menu)}
    arcs = [sorted((bits[v], mark.get((u, v), 0)) for v in menu[u]) for u in order]
    supports = []
    def visit(i, used, support):
        if i == len(arcs):
            supports.append(support)
            return
        for v, m in arcs[i]:
            if not used & v:
                visit(i+1, used | v, support | m)
    visit(0, 0, 0)
    return supports


def decision(used, size, private, a, b):
    """Witnesses for a list of size 'size', allowing repeated physical identities."""
    # Accumulate all but one position directly. Intersect bitsets for the last.
    all_rows = (1 << len(used))-1
    U = private | a | b
    avoids = {1 << i: sum(1 << j for j, m in enumerate(used) if not m & (1 << i))
              for i in range(U.bit_length())}
    allowed_cache = {0: all_rows}
    def allowed(rem):
        if rem not in allowed_cache:
            bit = rem & -rem
            allowed_cache[rem] = avoids[bit] & allowed(rem ^ bit)
        return allowed_cache[rem]
    result = 0
    for prefix in product(used, repeat=size-1):
        remaining = U
        for row in prefix:
            remaining &= row
        last = allowed(remaining)
        if not last:
            continue
        result |= 1
        if any(not m & (a | b) for m in prefix) or last & avoids[a] & avoids[b]:
            result |= 2
        if ((any(not m & a for m in prefix) and last & avoids[b])
            or (any(not m & b for m in prefix) and last & avoids[a])
            or any(not x & a and not y & b for x, y in permutations(prefix, 2))):
            result |= 4
        if result == 7:
            break
    return result


def routed(graph):
    def paths(s, t, taken):
        if s == t:
            yield taken | {s}
            return
        for v in graph[s] - taken:
            yield from paths(v, t, taken | {s})
    return any(not x & y for x in paths(0, 2, set()) for y in paths(1, 3, set()))


def reduction(graph, q):
    extended = {x: set(vs) for x, vs in graph.items()}
    extended[0].add(3)
    extended[1].add(2)
    sources, sinks = [0, 1], [2, 3]
    for _ in range(q-2):
        s, t = len(extended), len(extended)+1
        extended[s], extended[t] = {t}, set()
        sources.append(s)
        sinks.append(t)
    vertices = list(extended)
    extended[-1] = set(sources)
    for t in sinks:
        extended[t].add(-1)
    marked = {}
    private = 0
    for v in vertices:
        for j in range(q-1):
            w = v, j
            extended[v].add(w)
            extended[w] = {w, v}
            m = 8 * (private//8 + 1)
            marked[w, w] = m
            private |= m
            # Both possible sink marks are computed once, then each is ignored
            # when running the decision for the other variant of the reduction.
            marked[w, v] = {0: 1, 2: 2, 3: 4}.get(v, 0)
    rows = permutation_supports(extended, marked)
    straight = routed(graph)
    for b in [2, 4]:
        assert decision(rows, q-1, private, 1, b) == 0
        response = decision(rows, q, private, 1, b)
        expected = 7 if straight else (5 if b == 2 else 3)
        assert response == expected, (graph, q, b, response, expected)
    return len(rows)


def check_reduction(q, n):
    # Four terminals and n interior vertices. Crossed arcs are supplied by the
    # reduction, never by the input. All other allowed arcs vary independently.
    arcs = [(s,t) for s in [0,1]+list(range(4,4+n)) for t in range(2,4+n)
            if s != t and (s,t) not in {(0,3), (1,2)}]
    total = yes = 0
    for mask in range(1 << len(arcs)):
        graph = {v: set() for v in range(4+n)}
        for j, (s,t) in enumerate(arcs):
            if mask >> j & 1:
                graph[s].add(t)
        yes += routed(graph)
        total += reduction(graph,q)
    print(f"q={q}  interior={n}  directed inputs={1<<len(arcs)}  yes={yes}  supported permutations={total}")


def check_budget():
    # A loop on a non-central vertex uses its own name. Every other edge is
    # unmarked. The non-loop menus are given here explicitly.
    def enumerate_leaf(extra):
        name = dict(a=1,b=2,c=4,d=8,u=16,v=32)
        menu = {i: set(nexts) | (set() if i == 'o' else {i}) for i,nexts in extra.items()}
        marks = {(i,i): name[i] for i in menu if i != 'o'}
        return permutation_supports(menu,marks)
    left = enumerate_leaf(dict(o='ad', a='cb', b='o', c='o', d='b'))
    right = enumerate_leaf(dict(o='auv', a='b', b='o', u='o', v='o'))
    assert set(left) == {5, 10, 12} and set(right) == {19,35,48}
    def optimum(budget):
        for r in range(1, 6):
            for T in combinations(list(product(left,right)),r):
                if len({x for x,y in T}) > budget:
                    continue
                residual = 63
                for x,y in T:
                    residual &= x | y
                if not residual:
                    return r, T
    free, tight = optimum(3), optimum(2)
    print(f"budget sensitivity  unrestricted={free}  minimum budget={tight}")
    assert free[0] == 3 and tight[0] == 4


def check_cuts():
    arcs = list(permutations(range(3), 2)) + [(1,1)]
    configurations = layers = 0
    opts = [(a,b) for a in range(-1,3) for b in range(a,3)]
    for movable in combinations(range(6),2):
        marks = [e for e in range(7) if e not in movable]
        for signed in product(opts, repeat=2):
            bounds = [(0,1)]*7
            for e, B in zip(movable,signed):
                bounds[e] = B
            cuts = []
            for S in range(8):
                outgoing = {e for e,(u,v) in enumerate(arcs) if S >> u & 1 and not S >> v & 1}
                incoming = {e for e,(u,v) in enumerate(arcs) if S >> v & 1 and not S >> u & 1}
                slack = sum(bounds[e][1] for e in outgoing)-sum(bounds[e][0] for e in incoming)
                cuts.append((slack,sum(1<<e for e in outgoing if e in marks)))
            choices = set()
            for f in product(*(range(l,u+1) for l,u in bounds)):
                balance = [0,0,0]
                for (a,b),x in zip(arcs,f):
                    balance[a] += x
                    balance[b] -= x
                if not any(balance):
                    choices.add(sum(1<<e for e in marks if f[e]==0))
            configurations += 1
            assert bool(choices)==all(s>=0 for s,_ in cuts)
            if not choices:
                continue
            best = {}
            # Exact set union closure. Empty protection represents a nonempty
            # layer containing only the fault-free symbol.
            reach = {0}
            for r in range(1,len(marks)+1):
                reach = {x | y for x in reach for y in choices}
                for X in reach:
                    D = X
                    while True:
                        best.setdefault(D,r)
                        if not D:
                            break
                        D = (D-1)&X
            for D,t in best.items():
                ratio = max([1]+[((D & c).bit_count()+s-1)//s for s,c in cuts if s>0])
                assert ratio==t and all(s>0 or not D & c for s,c in cuts)
                layers += 1
    print(f"circulation networks={configurations}  feasible protection sets={layers}")


def check_four_cycles():
    from functools import reduce
    from operator import and_, or_
    def antichains(mask):
        candidates = [x for x in range(1,mask) if not x & ~mask]
        for q in range(2, 7):
            for A in combinations(candidates,q):
                if reduce(or_,A) != mask or reduce(and_,A):
                    continue
                if any(x & y in (x,y) for x,y in combinations(A,2)):
                    continue
                t = next(i for i in range(2,q+1)
                         if any(not reduce(and_,B) for B in combinations(A,i)))
                yield A,t
    def relations(A,k,b):
        res = set()
        for L in product(A,repeat=k):
            if len(set(L))>b or reduce(and_,L):
                continue
            for i,u in enumerate(L):
                for j,v in enumerate(L):
                    if not u & 1 and not v & 2:
                        res.add(i==j)
        return res
    cases = extra = 0
    for (A,t),(B,u) in product(antichains(15),antichains(19)):
        root = list(product(A,B))
        k = max(t,u)
        # Enumerate genuine global tables, then record projection sizes.
        profiles = set()
        for n in (k,k+1):
            for T in combinations(root,n):
                if not reduce(and_,(x|y for x,y in T)):
                    profiles.add((n,len({x for x,y in T}),len({y for x,y in T})))
        for b,c in product(range(t,k+2), range(u,k+2)):
            predicted = k if (relations(A,k,b) & relations(B,k,c)) else k+1
            actual = min(n for n,l,r in profiles if l<=b and r<=c)
            assert actual == predicted
            cases += 1
            extra += predicted > k
    print(f"four-cycle budgeted products={cases}  requiring k+1={extra}")


if __name__ == "__main__":
    check_budget()
    check_cuts()
    check_four_cycles()
    check_reduction(2,2)
    check_reduction(3,1)
