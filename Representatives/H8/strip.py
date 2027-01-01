"""缺口恢复和去重计数算法。Python 3.10+，不依赖枚举器。
公开接口 Plan(n,names)，Plan.answer(f,mask,phase)，Plan.options(limits)。
横位和服务从 1 编号，服务 j 用 mask 的第 j-1 位，空字符串表示无禁。
盒子由首位和依序排列的缺口选择集构成。None 表示不额外补交替行。
"""
from itertools import product
from math import prod


def inspect(n, names, f):
    pins, forced = {}, set()
    for e, name in sorted(names.items()):
        if not f or name != f:
            continue
        i = int(e[1:])
        if e[0] == 'V' and 1 < i <= n:
            forced.add(i-1)
            continue
        i, value = min(i, n), int(e[0] == 'V')
        if i in pins and pins[i][0] != value:
            return None, ['conflict', pins[i][1], e]
        pins[i] = (value, e)
    if not pins:
        return None, None
    pos = sorted(pins)
    gaps, cert = [], []
    for a, b in zip(pos, pos[1:]):
        p, q = pins[a][0], pins[b][0]
        if p ^ ((b-a) & 1) != q:
            win = frozenset(range(a+p, b, 2)) - forced
            fail = ['window', pins[a][1], pins[b][1]]
            if not win:
                return None, fail
            gaps.append(win)
            cert.append(fail)
    x = pins[pos[0]][0] ^ ((pos[0]-1) & 1)
    return (x, tuple(gaps)), cert


def restore(n, bit, holes):
    """按首位、缺口恢复唯一物理边集。"""
    x = [0, bit]
    holes = set(holes)
    for j in range(1, n):
        if j in holes and x[j]:
            raise ValueError('wrong offset')
        x.append(0 if j in holes else 1-x[j])
    x.append(0)
    row = []
    for i in range(1, n+2):
        if x[i]:
            row.extend(('U'+str(i), 'D'+str(i)))
        elif not x[i-1]:
            row.append('V'+str(i))
    return tuple(sorted(row))


def expand(n, box):
    c, windows = box
    for holes in product(*windows):
        yield restore(n, c, holes)


def project(box, l, r):
    """投影到块 [l,r]。保留 x_a,...,x_r，a=max(1,l-1)。"""
    x, windows = box
    a = max(1, l-1)
    def hidden(t):
        return range(sum(max(w) < t for w in windows), sum(min(w) < t for w in windows)+1)
    for left in hidden(a):
        for end in hidden(r):
            if left > end:
                continue
            parts = tuple(frozenset(j for j in w if a <= j < r) for w in windows[left:end])
            if all(parts):
                yield x ^ ((a-1-left) & 1), parts


def union_count(boxes):
    """相同首位和缺口数分组，容斥合并相同交。只保存非空笛卡尔积。"""
    grouped = {}
    for x, parts in set(boxes):
        grouped.setdefault((x, len(parts)), []).append(parts)
    total = 0
    for group in grouped.values():
        terms = {}
        for b in group:
            delta = {b: 1}
            for a, sign in terms.items():
                c = tuple(u & v for u, v in zip(a, b))
                if all(c):
                    delta[c] = delta.get(c, 0) - sign
            for c, sign in delta.items():
                terms[c] = terms.get(c, 0) + sign
                if not terms[c]:
                    del terms[c]
        total += sum(s*prod(map(len, b)) for b,s in terms.items())
    return total


class Plan:
    def __init__(self, n, names):
        valid = {c+str(i) for c in 'UDV' for i in range(1, n+1+(c=='V'))}
        if n < 2 or names.keys() - valid or not all(isinstance(f, str) for f in names.values()):
            raise ValueError('invalid graph')
        self.n = n
        self.data = {f:inspect(n, names, f) for f in sorted(set(names.values()) | {''})}
        self.core = {b for b,_ in self.data.values() if b is not None}
        phases = sorted(c for c,w in self.core if not w)
        self.default = phases[0] if phases else 0
        self.extra = (None,) if phases else (0,1)

    def answer(self, f, mask, phase=None):
        """返回 (原边元组,None) 或 (None,证书)。phase 是 options 返回的相位。"""
        if mask < 0 or mask >= (1 << (self.n-1)):
            raise ValueError('invalid query')
        box, cert = self.data[f]
        if box is None:
            if cert is not None:
                return None, cert
            c = self.default if phase is None else phase
            if c not in self.extra and c != self.default:
                raise ValueError('phase absent')
            return restore(self.n, c, ()), None
        x, windows = box
        holes = []
        for w, fail in zip(windows, cert):
            j = min((i for i in w if not (mask >> (i-1)) & 1), default=None)
            if j is None:
                return None, fail
            holes.append(j)
        return restore(self.n, x, holes), None

    def boxes(self, phase):
        if phase not in self.extra:
            raise ValueError('invalid table')
        return self.core if phase is None else self.core | {(phase, ())}

    def table(self, phase):
        return {row for b in self.boxes(phase) for row in expand(self.n, b)}

    def count(self, phase, l=1, r=None):
        r = self.n if r is None else r
        if not 1 <= l <= r <= self.n:
            raise ValueError('invalid interval')
        return union_count(p for box in self.boxes(phase) for p in project(box,l,r))

    def options(self, limits):
        """给出所有符合预算的最短表，由补充相位和最少行数表示。空字典表示超预算。"""
        return {p:self.count(p) for p in self.extra if
                all(self.count(p,l,r) <= b for (l,r),b in limits.items())}


def tree(l, r):
    if l == r:
        return []
    mid = (l+r)//2
    return [(l,mid),(mid+1,r)] + tree(l,mid) + tree(mid+1,r)


def family_a(n):
    return {edge:'f'+str(i) for i in range(1,n) for edge in ('D'+str(i),'U'+str(i+1))}


def family_b(k):
    return 3*k+2, {'U'+str(i):'b' for i in [1] + list(range(2,3*k+3,3))}


if __name__ == '__main__':
    demo = Plan(3, {'D1':'a','U2':'a'})
    print('two shortest tables', [sorted(demo.table(p)) for p in demo.extra])
    print('budgets', demo.options({(1,1):1, (3,3):1}))
    print('success', demo.answer('a',2))
    print('failure', demo.answer('a',1))
    n, names = family_b(100)
    plan = Plan(n,names)
    print('n =', n, 'length =', plan.count(0))
