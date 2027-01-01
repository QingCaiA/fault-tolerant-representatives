"""Exact finite-table audit of zero-fast-read modes. No external packages.
One frozen pair of station maps at a time. Costs are integers after scaling.
Rows 0..h-1 are selected, later rows are archive-only. Input keys are
the two station outputs, not the old private symbol. No program reads a cost.
"""
from itertools import combinations, product
from functools import lru_cache
from fractions import Fraction
from collections import defaultdict
import json


def powerset(a):
    for n in range(1, len(a)+1):
        yield from combinations(a, n)


def modes(W, key, h, K, slow):
    """Emit source domain -> distinct exact row relations -> one witness.
    The witness is (private symbol of each original, response sets by key).
    """
    assert len(W) == len(key) and 0 < h <= len(W) and K > 0
    U = sorted(set().union(*W))
    def opening(G):
        return all(any(x not in W[i] for i in G) for x in [None]+U)
    @lru_cache(None)
    def readable(G, s):
        if len(G) <= 1:
            return True
        if not s:
            return False
        for x in U:
            P = tuple(i for i in G if x in W[i])
            if 0 < len(P) < len(G) and readable(P, s-1) and readable(
                    tuple(i for i in G if i not in P), s-1):
                return True
        return False
    @lru_cache(None)
    def replies(G):
        A = [j for j in range(h) if all(W[i].isdisjoint(W[j]) for i in G)]
        # All inclusion-minimal common opening sets. Each member has
        # a forcing ban (possibly the empty ban), so it actually occurs.
        out = []
        for B in powerset(A):
            if not any(set(L) <= set(B) for L in out) and opening(B):
                out.append(B)
        return out
    partitions = {}
    for w in product(range(K), repeat=len(W)):
        by_key = defaultdict(list)
        for i, pair in enumerate(key):
            by_key[pair, w[i]].append(i)
        parts = tuple(sorted(tuple(B) for B in by_key.values()))
        if all(readable(B, slow) for B in parts):
            partitions.setdefault(parts, w)
    ans = {}
    for I in powerset(range(h)):
        if not opening(I):
            continue
        ans[I] = {}
        for parts, w in partitions.items():
            groups = [tuple(i for i in B if i in I) for B in parts]
            groups = [G for G in groups if G]
            for targets in product(*(replies(G) for G in groups)):
                cells = {i: B for G, B in zip(groups, targets) for i in G}
                E = tuple((i, cells[i]) for i in I)
                ans[I].setdefault(E, w)
    return ans


def extend(E, score, cost):
    out = {}
    for i, targets in E:
        if i in score:
            for j in targets:
                z = score[i] + cost[j]
                if j not in out or z > out[j]:
                    out[j] = z
    return out


def target(E):
    return tuple(sorted({j for _, B in E for j in B}))


def mean(I, matrix, p):
    # Max entry of each diagonal of powers 1..|I|, divided by day count.
    Z = dict(matrix)
    best = None
    for r in range(1, len(I)+1):
        for i in I:
            if (i,i) in Z:
                v = Fraction(Z[i,i], p*r)
                best = v if best is None else max(best, v)
        new = {}
        for (i,j), a in Z.items():
            for k in I:
                if (j,k) in matrix:
                    z = a+matrix[j,k]
                    if (i,k) not in new or new[i,k] < z:
                        new[i,k] = z
        Z = new
    assert best is not None
    return best


def period(M, cost, p):
    """Prune duplicate and dominated matrices with equal support endpoints."""
    assert p >= 1
    best = None
    def dominates(A, B):
        return all(k in B and v <= B[k] for k,v in A.items())
    for I in M:
        layer = {I: [({(i,i): 0 for i in I}, ())]}
        for t in range(p):
            pending = defaultdict(list)
            for J, states in layer.items():
                for E in M[J]:
                    H = target(E)
                    if t+1 == p and H != I:
                        continue
                    for A, path in states:
                        B = {}
                        for i in I:
                            score = {j: a for (r,j),a in A.items() if r == i}
                            for j,a in extend(E,score,cost).items():
                                B[i,j] = a
                        cell = pending[H]
                        if any(dominates(D,B) for D,_ in cell):
                            continue
                        cell[:] = [(D,q) for D,q in cell if not dominates(B,D)]
                        cell.append((B,path+(E,)))
            layer = pending
        for B,path in layer.get(I,[]):
            v = mean(I, B, p)
            if best is None or v < best[0]:
                best = (v,path)
    return best


def check_cycle(path, cost):
    """Recompute every simple cycle directly in the lifted row graph."""
    edges = {}
    for t,E in enumerate(path):
        assert target(E) == tuple(i for i,_ in path[(t+1)%len(path)])
        for i,B in E:
            edges[t,i] = [((t+1)%len(path),j) for j in B]
    def loops(P, a):
        for w in edges[P[-1]]:
            if w == P[0]:
                yield Fraction(a, len(P))
            elif w not in P and w > P[0]:
                yield from loops(P+(w,), a+cost[w[1]])
    return max(z for u in edges for z in loops((u,), cost[u[1]]))


def threshold(M, cost, q):
    """Free date, rational threshold. Level search until failure or dominance.
    Use all rows of each opening I as possible starts. No dominance across
    unrelated prefixes. Scores are analysis variables, never transmitted.
    """
    q = Fraction(q)
    step = [v*q.denominator-q.numerator for v in cost]
    current = []
    for I in M:
        if max(step[i] for i in I) <= 0:
            current.append((I, {i:step[i] for i in I}, (), ()))
    depth = 1
    while current:
        nxt = []
        for I, a, old, path in current:
            hist = old+((I,a),)
            for E in M[I]:
                b = extend(E, a, step)
                if max(b.values()) > 0:
                    continue
                J = target(E)
                for k,(H,base) in enumerate(hist):
                    if J == H and all(b[j] <= base[j] for j in J):
                        return True, depth+1, (path+(E,))[k:]
                nxt.append((J,b,hist,path+(E,)))
        current = nxt
        depth += 1
    return False, depth, ()


def report(W, key, cost, K, s, periods, thresholds):
    M = modes(W,key,len(cost),K,s)
    out = {"domains":len(M), "modes":sum(map(len,M.values())), "periods":{}, "free":{}}
    for p in periods:
        best = period(M,cost,p)
        if best is None:
            out["periods"][p] = None
            continue
        value,path = best
        assert check_cycle(path,cost) == value
        out["periods"][p] = {"value":str(value), "steps":[
            {"relation":E, "private":M[tuple(i for i,_ in E)][E]} for E in path]}
    for q in thresholds:
        ok,n,path = threshold(M,cost,q)
        if ok:
            assert check_cycle(path,cost) <= q
        out["free"][str(q)] = {"yes":ok,"days":n,"period":len(path)}
    return out


if __name__ == "__main__":
    assert __debug__
    W = [{x} for x in "abcd"]
    result = report(W, [(0,0)]*4, [0,0,0,1], 2, 2,
                    [1,2,3], [0,Fraction(3,10),Fraction(1,3),Fraction(1,2)])
    M = modes(W, [(0,0)]*4, 4, 2, 2)
    values = {}
    for p in range(1,13):
        got,path = period(M,[0,0,0,1],p)
        want = Fraction(1,2) if p == 1 else Fraction((p+2)//3,p)
        assert got == want
        values[p] = str(got)
    result["series"] = values
    assert [z["yes"] for z in result["free"].values()] == [False,False,True,True]
    print(json.dumps(result, indent=2))
