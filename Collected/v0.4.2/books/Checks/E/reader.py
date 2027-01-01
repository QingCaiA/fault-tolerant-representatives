"""Stateless full extension for the fixed star operation. Python >= 3.10.

Seed(n, patterns): disjoint cubes over 0,1,* of length n, for the common
allowed set. read_short(c,w) returns three (prefix, number_of_trailing_zeros)
pairs. read(c,w) expands with a guard. Columns X,Y,Z are 0,1,2.
"""
from itertools import combinations

ABC = '01#ABCDEFHJOQSWZ'
_INDEX = {a: i for i, a in enumerate(ABC)}
_DIGITS = {a: a for a in ABC} | {'*': '01', '?': ABC}


def _tag(w, tag, chars='01'):
    return len(w) > 1 and w[0] == tag and not w[1:].strip(chars)


def _zero(w, tag):
    return w.startswith(tag) and not w[1:].strip('0')


def _special(w):
    return _tag(w, 'Z') or _tag(w, 'C', '1')


def op(x, y):
    if _zero(x, 'F') and len(x) > len(y):
        return x
    if _zero(y, 'S'):
        if _tag(x, 'O'):
            return 'Z' + x[1:]
        if _tag(x, 'J', '1'):
            return 'C' + x[1:]
    if _tag(x, 'A'):
        if y == 'B' + x[1:]:
            return 'Z' + x[1:]
        if y == 'Q' + '1' * (len(x)-1):
            return 'C' + y[1:]
    if _tag(x, 'D') and y == 'E' + x[1:]:
        return 'Z' + x[1:]
    if y.startswith('H') and '#' in y:
        z, tail = y[1:].rsplit('#', 1)
        if not tail.strip('0') and not _special(z):
            return z
    return ''


def _cover(mask, p):
    return all(a == '*' or a == b for a, b in zip(mask, p))


class Seed:
    def __init__(self, n, patterns):
        masks = tuple(patterns)
        if type(n) is not int or n < 1 or not masks or any(
                not isinstance(m, str) or len(m) != n or set(m) - set('01*')
                for m in masks):
            raise ValueError('nonempty list of n-bit cubes required')
        if any(all(x == y or '*' in (x, y) for x, y in zip(a, b))
               for a, b in combinations(masks, 2)):
            raise ValueError('overlapping cubes')
        self.n, self.patterns = n, masks
        self.p = min(m.replace('*', '0') for m in masks)
        self.count = sum(1 << m.count('*') for m in masks)

    def _blocked(self, x):
        return len(x) == self.n + 1 and (
            _tag(x, 'J', '1') or _tag(x, 'O') or
            (_tag(x, 'D') and not any(_cover(m, x[1:]) for m in self.patterns)))

    def _center(self, k):
        return self.p if k == self.n else '0' * k

    def _masks(self, col, m):
        """Signed indicator expansion at length m. * binary, ? unrestricted."""
        yield 1, '?' * m
        k = m - 1
        if col != 1 and m >= 1:
            yield -1, 'F' + '0' * k
        if col == 2 and k >= 1:
            yield -1, 'C' + '1' * k
            yield -1, 'Z' + '*' * k
        if col == 0 and k >= 1:
            yield -1, 'A' + '*' * k
            yield -1, 'D' + self._center(k)
        if col in (0, 2) and m == self.n + 1 + (col == 2):
            head = 'W' if col == 2 else ''
            yield -1, head + 'J' + '1' * self.n
            yield -1, head + 'O' + '*' * self.n
            yield -1, head + 'D' + '*' * self.n
            for mask in self.patterns:
                yield 1, head + 'D' + mask
        if col == 1 and k >= 1:
            yield -1, 'Q' + '1' * k
            yield -1, 'B' + '*' * k
            yield 1, 'B' + self._center(k)
            yield -1, 'E' + self._center(k)
            yield -1, 'H' + '?' * (m-2) + '#'
            if m >= 3:
                yield 1, 'HF' + '0' * (m-3) + '#'
            if m >= 4:
                yield 1, 'HC' + '1' * (m-4) + '#'
                yield 1, 'HZ' + '*' * (m-4) + '#'

    def _order(self, col, *, word=None, index=0):
        """Rank a residual word or select a residual word by zero-based rank."""
        m = 0
        while True:
            rows = [(mask, sign << (4*mask.count('?') + mask.count('*')))
                    for sign, mask in self._masks(col, m)]
            size = sum(v for mask, v in rows)
            if (m == len(word) if word is not None else index < size):
                break
            index += size if word is not None else -size
            m += 1
        out = []
        for j in range(m):
            sizes = [0] * len(ABC)
            for mask, v in rows:
                chars = _DIGITS[mask[j]]
                for a in chars:
                    sizes[_INDEX[a]] += v // len(chars)
            if word is None:
                t = 0
                while index >= sizes[t]:
                    index -= sizes[t]
                    t += 1
                a = ABC[t]
            else:
                a = word[j]
                index += sum(sizes[:_INDEX[a]])
            out.append(a)
            rows = [(mask, v // len(_DIGITS[mask[j]])) for mask, v in rows
                    if a in _DIGITS[mask[j]]]
        if sum(v for mask, v in rows) != 1:
            raise RuntimeError('bad residual classification')
        return ''.join(out) if word is None else index

    def read_short(self, c, w):
        if type(c) is not int or c not in (0, 1, 2) or not isinstance(w, str) or set(w)-set(ABC):
            raise ValueError('invalid point')
        if c == 1 and w.startswith('H') and w.endswith('#'):
            z = w[1:-1]
            if not _special(z) and not _zero(z, 'F'):
                c, w = 2, z
        if c == 2 and w.startswith('W') and self._blocked(w[1:]):
            c, w = 0, w[1:]
        if c == 0 and self._blocked(w):
            return (w, 0), ('HW' + w + '#', 0), ('W' + w, 0)
        if c != 1 and _zero(w, 'F'):
            i = len(w)-1
            return ('F', i), (self._order(1, index=i), 0), ('F', i)
        k = len(w)-1
        center = self._center(k)
        if k >= 1:
            if w == ('A' + center, 'Q' + '1'*k, 'C' + '1'*k)[c]:
                return ('A' + center, 0), ('Q' + '1'*k, 0), ('C' + '1'*k, 0)
            if w == ('D' + center, 'E' + center, 'Z' + center)[c]:
                return ('D' + center, 0), ('E' + center, 0), ('Z' + center, 0)
            if _tag(w, 'ABZ'[c]) and w[1:] != center:
                return tuple((a + w[1:], 0) for a in 'ABZ')
        i = self._order(c, word=w)
        if c == 1:
            return ('F', i), (w, 0), ('F', i)
        x, z = (w, self._order(2, index=i)) if c == 0 else (self._order(0, index=i), w)
        return (x, 0), ('H' + z + '#', 0), (z, 0)

    def read(self, c, w, limit=1_000_000):
        packed = self.read_short(c, w)
        if any(len(prefix)+r > limit for prefix, r in packed):
            raise OverflowError('coordinate too long, use read_short')
        return tuple(prefix+'0'*r for prefix, r in packed)
