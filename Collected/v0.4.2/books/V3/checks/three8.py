"""三盘八名。只用标准库，直接从逐盘名单、真实单射和全部原历史计算。"""
import json
from collections import Counter
from itertools import combinations, permutations, product
from math import factorial, prod

N = 8
P = 1009
QUERIES = [0] + [1 << j for j in range(N)]


def relabeling(p):
    # 对七种非空邻域的盘号重排，返回由旧坐标读取的新坐标次序。
    return tuple(sum(1 << p[i] for i in range(3) if mask >> i & 1) - 1
                 for mask in range(1, 8))


ORDERS = [relabeling(p) for p in permutations(range(3))]


def injection_weights(counts):
    names = [typ for typ, count in enumerate(counts, 1) for _ in range(count)]
    lists = [[1 << i for i, typ in enumerate(names) if typ >> j & 1]
             for j in range(3)]
    return Counter(x | y | z for x, y, z in product(*lists)
                   if x != y and y != z and z != x)


def safe_and_win(columns):
    safe = [x for x in columns if all(any((y & (x | b)) == 0 for y in columns)
                                     for b in QUERIES)]
    win = all(any((x & b) == 0 for x in safe) for b in QUERIES)
    return len(safe), win


def observed_rank(columns):
    # 开局和全部原昨日，包括可能删去的昨日。相同筛选可合并。
    banned = sorted({y | b for y in [0] + columns for b in QUERIES})
    basis = {}
    for test in banned:
        row = [int((x & test) == 0) for x in columns]
        for j in range(len(columns)):
            c = row[j]
            if c == 0:
                continue
            if j not in basis:
                inv = pow(c, -1, P)
                basis[j] = [(v * inv) % P for v in row]
                break
            pivot = basis[j]
            for k in range(j, len(columns)):
                row[k] = (row[k] - c * pivot[k]) % P
    return len(basis)


def main():
    if any(P % d == 0 for d in range(2, int(P**0.5) + 1)):
        raise ValueError("modulus must be prime")
    totals = Counter()
    stats = {k: Counter() for k in ["no_injection", "cannot_win", "win"]}
    for bars in combinations(range(1, N + 7), 6):
        points = (0,) + bars + (N + 7,)
        counts = tuple(b - a - 1 for a, b in zip(points, points[1:]))
        orbit = {tuple(counts[i] for i in order) for order in ORDERS}
        if counts != min(orbit):
            continue
        labeled = len(orbit) * factorial(N) // prod(factorial(x) for x in counts)
        weights = injection_weights(counts)
        columns = sorted(weights)
        safe, win = safe_and_win(columns)
        rank = observed_rank(columns)
        category = "win" if win else ("cannot_win" if columns else "no_injection")
        data = stats[category]
        data["orbits"] += 1
        data["name_orbits"] += len(orbit)
        data["labeled"] += labeled
        data["full_column_rank_mod_p"] += int(rank == len(columns))
        data["nonuniform_multiplicities"] += int(len(set(weights.values())) > 1)
        data["sum_injections_over_reps"] += sum(weights.values())
        data["sum_occupancies_over_reps"] += len(columns)
        data["sum_safe_over_reps"] += safe
        data["sum_rank_mod_p_over_reps"] += rank
        totals["labeled"] += labeled
        totals["orbits"] += 1
        totals["name_orbits"] += len(orbit)
        totals["labeled_injections"] += labeled * sum(weights.values())
        if win and rank != len(columns):
            raise ArithmeticError((counts, len(columns), rank))
    if totals["labeled"] != 7**N or totals["name_orbits"] != 3003:
        raise ArithmeticError("coverage")
    if totals["labeled_injections"] != N * (N-1) * (N-2) * 4**3 * 7**(N-3):
        raise ArithmeticError("injection count")
    print(json.dumps(dict(n=N, prime=P, totals=totals, classes=stats), indent=2))


if __name__ == "__main__":
    main()
