"""独立有限核验。只使用物理边、顶点、原服务、故障和原边投影。

solve(n, names) 的 names 例为 {"D1": "a", "U2": "a"}。省略边名或用空串
表示无名。返回的 rows 是原编号元组列表，按 U1,…,Un 的出现字从小到大排。
answers[(f, mask)] 的第 i 位表示 rows[i] 能否回答该请求，服务 j 在 mask
的第 j-1 位，无禁用 f=""。tables 是全部不同最短表，每表按 rows 位集编码。
budget 接受 {(l,r): 上限}，两端均含，从 1 计。返回最小根表长或 None。

直接运行本文件可用小图的全子表扫描交叉检查搜索器。需要 Python 3.10+。
"""

from functools import lru_cache
from itertools import product


def _graph(n):
    # 两排顶点编号分别为 0,…,n 和 n+1,…,2n+1。边值是两端点和服务掩码。
    edges = {}
    for col in range(n + 1):
        up, down = col, col + n + 1
        j = col + 1
        edges[f"V{j}"] = (up, down, 0)
        if col < n:
            labels = sum(1 << (s - 1) for s in (j - 1, j) if 1 <= s < n)
            edges[f"U{j}"] = (up, up + 1, labels)
            edges[f"D{j}"] = (down, down + 1, 0)
    return edges


@lru_cache(maxsize=8)
def _enumerate(n):
    edges = _graph(n)
    incidence = [[] for _ in range(2 * n + 2)]
    for e, (a, b, _) in edges.items():
        both = (1 << a) | (1 << b)
        for v in (a, b):
            incidence[v].append((e, both))

    def match(free, chosen):
        if not free:
            yield tuple(sorted(chosen))
            return
        # 第一个未匹配顶点的所有可用物理边，逐一尝试。
        v = (free & -free).bit_length() - 1
        for e, both in incidence[v]:
            if free & both == both:
                yield from match(free ^ both, chosen + (e,))

    rows = list(match((1 << len(incidence)) - 1, ()))
    rows.sort(key=lambda row: tuple(f"U{i}" in row for i in range(1, n + 1)))
    labels = []
    for row in rows:
        union = 0
        for e in row:
            union |= edges[e][2]
        labels.append(union)
    return tuple(rows), tuple(labels)


def _bits(x):
    while x:
        bit = x & -x
        yield bit
        x ^= bit


def _minimum(answers, fits, all_tables):
    # 一条非空候选集就是一条需要命中的约束。只去完全相同的约束。
    constraints = sorted(set(answers.values()) - {0}, key=lambda a: (a.bit_count(), a))
    forced = 0
    rest = []
    for a in constraints:
        if a.bit_count() == 1:
            forced |= a
        elif not (a & forced):
            rest.append(a)
    best = None
    tables = []
    seen = set()

    def search(chosen):
        nonlocal best, tables
        size = chosen.bit_count()
        if best is not None and (size > best or (size == best and not all_tables)):
            return
        if chosen in seen or not fits(chosen):
            return
        seen.add(chosen)
        for a in rest:
            if not chosen & a:
                if best is None or size < best:
                    for bit in _bits(a):
                        search(chosen | bit)
                return
        if best is None or size < best:
            best, tables = size, []
        tables.append(chosen)

    search(forced)
    return best, sorted(tables)


def solve(n, names):
    if not isinstance(n, int) or n < 2:
        raise ValueError("n >= 2")
    if names.keys() - _graph(n).keys() or not all(isinstance(f, str) for f in names.values()):
        raise ValueError("invalid name or physical edge")
    rows, labels = _enumerate(n)
    failures = [{names[e] for e in row if names.get(e)} for row in rows]
    answers = {}
    first = 0
    for f in sorted({""} | set(names.values())):
        eligible = [(1 << i, labels[i]) for i in range(len(rows)) if f not in failures[i]]
        for mask in range(1 << (n - 1)):
            a = sum(bit for bit, service in eligible if service & mask == mask)
            answers[f, mask] = a
            first |= a & -a
    shortest, tables = _minimum(answers, lambda chosen: True, True)
    return dict(rows=list(rows), answers=answers, baseline=first.bit_count(),
                shortest=shortest, tables=tables)


def budget(n, rows, answers, limits):
    projections = []
    for (l, r), bound in limits.items():
        if not 1 <= l <= r <= n:
            raise ValueError("invalid block interval")
        area = {f"{kind}{j}" for j in range(l, r + 1) for kind in "UDV"}
        if r == n:
            area.add(f"V{n + 1}")
        projections.append(([frozenset(area.intersection(row)) for row in rows], bound))

    def fits(chosen):
        idx = [bit.bit_length() - 1 for bit in _bits(chosen)]
        return all(len({projection[i] for i in idx}) <= bound
                   for projection, bound in projections)

    # 投影去重后的大小随加行单调不降，超限分支可安全停止。
    return _minimum(answers, fits, False)[0]


def _selftest():
    # 独立扫描所有根子表，不用搜索器的分支次序或剪枝。
    count = 0
    for n in (2, 3, 4, 5):
        edges = _graph(n)
        namesets = [dict(zip(edges, seq)) for seq in product(("", "a"), repeat=len(edges))] if n <= 3 else []
        namesets.extend({e: "ab"[(i + t) % 2] for i, e in enumerate(edges) if (i + t) % 5 < 3}
                        for t in range(10))
        namesets.append({})
        for names in namesets:
            result = solve(n, names)
            rows, ans = result["rows"], result["answers"]
            if len(set(rows)) != len(rows) or any(
                sorted(v for e in row for v in edges[e][:2]) != list(range(2 * n + 2)) for row in rows
            ):
                raise ValueError("invalid matching")
            good = [t for t in range(1 << len(rows)) if all(not a or t & a for a in ans.values())]
            k = min(map(int.bit_count, good))
            if k != result["shortest"] or result["tables"] != [t for t in good if t.bit_count() == k]:
                raise ValueError("table search", n, names)
            for limit in (1, 2):
                split = n // 2
                def ok(t):
                    chosen = [row for i, row in enumerate(rows) if t >> i & 1]
                    return all(len({tuple(e for e in row if (int(e[1:]) <= split) == left)
                                    for row in chosen}) <= limit for left in (True, False))
                expected = min((t.bit_count() for t in good if ok(t)), default=None)
                got = budget(n, rows, ans, {(1, split): limit, (split + 1, n): limit})
                if expected != got:
                    raise ValueError("budget search", n, names, limit)
            count += 1
    print(f"PASS {count} inputs, {2 * count} budget comparisons against exhaustive subsets")


if __name__ == "__main__":
    _selftest()
