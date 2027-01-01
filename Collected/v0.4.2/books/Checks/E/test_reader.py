"""Finite direct tests, including independent enumeration of residual lists."""
import json
from itertools import product
from reader import ABC, Seed, op


def words(chars, k):
    return map(''.join, product(chars, repeat=k))


def check_edge(seed, e):
    assert op(*e[:2]) == e[2]
    for c, w in enumerate(e):
        assert seed.read(c, w) == e


def small():
    n, allowed = 2, {'01', '11'}
    seed = Seed(n, ['*1'])
    assert seed.p == '01' and seed.count == 2
    q = 3
    words_q = [s for k in range(q+1) for s in words(ABC, k)]
    # Enumerate frozen rows, special rows and forbidden tags without mask arithmetic.
    banned = ['J11'] + ['O'+p for p in words('01', n)]
    banned += ['D'+p for p in words('01', n) if p not in allowed]
    fixed = [(x, 'HW'+x+'#', 'W'+x) for x in banned]
    sp = []
    for k in range(1, q+1):
        a = '01' if k == 2 else '0'*k
        sp.extend([('A'+a, 'Q'+'1'*k, 'C'+'1'*k), ('D'+a, 'E'+a, 'Z'+a)])
        sp.extend(('A'+p, 'B'+p, 'Z'+p) for p in words('01', k) if p != a)
    for e in fixed + sp:
        check_edge(seed, e)
    F = {'F'+'0'*i for i in range(q+1)}
    X = [s for s in words_q if s not in F | {e[0] for e in fixed+sp}]
    V = [s for s in words_q if s not in F | {e[2] for e in fixed+sp}]
    used_y = {e[1] for e in fixed + sp} | {'H'+z+'#' for z in V}
    Y = [s for s in words_q if s not in used_y]
    for x, z in zip(X, V):
        assert seed.read(0, x) == (x, 'H'+z+'#', z)
    for i, y in enumerate(Y):
        assert seed.read_short(1, y) == (('F', i), (y, 0), ('F', i))
    for c in range(3):
        for w in words_q:
            e = seed.read(c, w)
            assert e[c] == w
            check_edge(seed, e)
    return dict(queries=3*len(words_q), normal_pairs=min(len(X), len(V)), right_ranks=len(Y))


def large():
    n = 1024
    a = '011'+'0'*(n-3)
    b = '101'+'1'*(n-3)
    f = '0'*n
    seed = Seed(n, ['101'+'*'*(n-3), '011'+'*'*(n-3)])
    assert seed.count == 2**(n-2) and a == seed.p
    for x in ('J'+'1'*n, 'O'+a, 'D'+f):
        check_edge(seed, (x, 'HW'+x+'#', 'W'+x))
    check_edge(seed, ('A'+a, 'Q'+'1'*n, 'C'+'1'*n))
    check_edge(seed, ('D'+a, 'E'+a, 'Z'+a))
    check_edge(seed, ('A'+b, 'B'+b, 'Z'+b))
    for c, w in [(0, 'D'+b), (2, 'WD'+b), (0, 'F'+'0'*n), (2, '#'*n)]:
        e = seed.read(c, w)
        assert e[c] == w
        check_edge(seed, e)
    y = '0'*n
    x, t, z = seed.read_short(1, y)
    assert x == z and x[0] == 'F' and x[1] >= 16**(n-2) and t == (y, 0)
    try:
        seed.read(1, y)
    except OverflowError:
        return dict(n=n, explicit_edges=10, right_rank_bits=x[1].bit_length())
    raise AssertionError('expansion guard failed')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('enable assertions')
    for bad in [[], ['0'], ['01', '0*'], ['2*']]:
        try:
            Seed(2, bad)
        except ValueError:
            continue
        raise AssertionError('invalid masks accepted')
    print(json.dumps({'small': small(), 'large': large()}, sort_keys=True))
