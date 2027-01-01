"""50 盘三日策略。Python >= 3.10，仅标准库，保持断言。"""



def instance():
    """按原盘顺序编号，q=0。组内依次为各专盘、C/e 盘、跨池盘。"""
    labels = iter(range(1, 120))
    groups, lists = [], []
    for r, m in ((2, 4), (7, 3), (7, 3)):
        pools = [tuple(next(labels) for _ in range(3)) for _ in range(r)]
        colors, e = tuple(next(labels) for _ in range(m)), next(labels)
        groups.append((pools, colors, e))
        lists.extend([pools[0]+(0,), *pools[1:], colors+(e,), sum(pools, ())+(e,)])
    H = tuple(next(labels) for _ in range(29))
    F = tuple(next(labels) for _ in range(29))
    lists.extend([H]*14+[H+F]*14)
    assert len(lists) == 50 and set().union(*lists) == set(range(120))
    return groups, lists, H, F


groups, lists, H, F = instance()
requests = [None, *range(120)]
target = frozenset(H[:14]+F[:14])


def check(row):
    taken = frozenset(row)
    assert len(row) == len(taken) == 50
    assert all(person in allowed for person, allowed in zip(row, lists))
    return taken


def last_day(yesterday, ban):
    """直接对 50 张原名单做增广，取一份可执行的原始单射。"""
    owner = {}
    def augment(i, seen):
        for person in lists[i]:
            if person in seen or person == ban or person in yesterday:
                continue
            seen.add(person)
            if person not in owner or augment(owner[person], seen):
                owner[person] = i
                return True
        return False
    for disk in sorted(range(50), key=lambda i: len(lists[i])):
        assert augment(disk, set()), (disk, yesterday, ban)
    row = [None]*50
    for person, disk in owner.items():
        row[disk] = person
    used = check(row)
    assert not yesterday & used and ban not in used
    return row


def build():
    # 每个首日下标集与目标有交，因此每个次日 H 集都不等于目标 H 集。
    starts = [{*range(13), 14}, {13, *range(15, 28)}, set(range(1, 15))]
    assert starts[0].isdisjoint(starts[1])
    assert not set.intersection(*starts)
    def tail(I):
        assert len(I) == 14
        return [pool[j] for pool in (H, F) for j in sorted(I)]
    first, second = [], []
    for s, I in enumerate(starts):
        row = []
        for i, (A, C, e) in enumerate(groups):
            row.extend([A[0][(s+1)%3], *[p[s] for p in A[1:]],
                        C[s+int(i == 0)], A[0][(s+2)%3]])
        row.extend(tail(I))
        y = check(row)
        first.append(row)
        J = set(range(29))-I
        batch = []
        for t, missing in enumerate(sorted(J)):
            # t=0 为 G^3，1..3 为借名 A，4..6 为借名 U，其余为第一组 A。
            action = []
            k = (s+1+t%2)%3
            for i, (A, C, e) in enumerate(groups):
                borrow = t in (1+i, 4+i) or (i == 0 and t >= 7)
                color = (C[0] if t == 0 else C[1+k]) if i == 0 else C[k]
                action.extend([0 if borrow else A[0][s], *[p[k] for p in A[1:]],
                               color, A[0][s] if t == 4+i else e])
            action.extend(tail(J-{missing}))
            x = check(action)
            assert not x & y and (0 in x) == (t != 0)
            assert x & set(H) != set(H[:14]) and not target <= x
            batch.append(action)
        assert not set.intersection(*map(set, batch))
        second.append(batch)
    assert not set.intersection(*map(set, first))
    assert len({check(r) for r in first}) == 3
    assert len({check(x) for batch in second for x in batch}) == 45
    # 同时检查因果选行。首日只用首禁，次日只加昨日和当天请求。
    for b in requests:
        s = next(i for i, row in enumerate(first) if b not in row)
        for c in requests:
            action = next(x for x in second[s] if c not in x)
            assert not check(action) & check(first[s])
    endings = 0
    for batch in second:
        for action in batch:
            for ban in requests:
                last_day(check(action), ban)
                endings += 1
    assert endings == 45*121
    print('first = 3, second = 45, prefix pairs =', len(requests)**2,
          'last-day matchings =', endings)
    return second



if __name__ == '__main__':
    if not __debug__: raise RuntimeError('Run without -O')
    build()
    print('PASS')
