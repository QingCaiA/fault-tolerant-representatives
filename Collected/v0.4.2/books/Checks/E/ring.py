"""Independent double-copy ring checks. Python 3.10+, no dependencies."""
from argparse import ArgumentParser
from collections import Counter
from functools import cache
from itertools import combinations, combinations_with_replacement
import json


def bits(mask):
    while mask:
        b = mask & -mask
        yield b.bit_length() - 1
        mask ^= b


def subsets(mask):
    current = mask
    while current:
        yield current
        current = (current - 1) & mask


def unite(indices):
    z = 0
    for i in indices:
        z |= 1 << i
    return z


def make_ring(m):
    # Each bit represents one type (both originals occupy the same names).
    n = 4*m
    def ix(t, a, b):
        return 4*(t % m) + 2*a + b
    h = [[unite(ix(t, a, b) for b in range(2)) for a in range(2)] for t in range(m)]
    p = [[unite(ix(t, a, b) for a in range(2)) for b in range(2)] for t in range(m)]
    edges = set()
    columns = {1 << i for i in range(n)}
    for i, j in combinations(range(n), 2):
        t, u = i//4, j//4
        if (i//2 == j//2 or
                ((t+1) % m == u and i % 2 == (j//2) % 2) or
                ((u+1) % m == t and j % 2 == (i//2) % 2)):
            edges.add((i, j))
        else:
            columns.add((1 << i) | (1 << j))
    for t in range(m):
        for group in p[t]:
            for j in range(4):
                columns.add(group | (1 << (4*((t+2) % m) + j)))
    names = sorted(columns)
    assert len(names) == 8*m*m and len(edges) == 10*m
    occ = [unite(k for k, name in enumerate(names) if name >> i & 1) for i in range(n)]
    adj = [unite(j for j in range(n) if not (occ[i] & occ[j])) for i in range(n)]
    observed = {(i,j) for i in range(n) for j in bits(adj[i]) if i < j}
    assert observed == edges and all(x.bit_count() == 5 for x in adj)
    return names, occ, adj, h, p


def static(m, names, adj):
    # Raw id 2*i+j means type i and variant j; both have unit price and weight.
    n = 4*m
    raw_names = [unite(2*i+j for i in bits(c) for j in (0, 1)) for c in names]
    raw_adj = [unite(2*i+j for i in bits(a) for j in (0, 1)) for a in adj]
    gold = unite(2*i for i in range(n))
    assert all((3 << (2*i)) in raw_names for i in range(n))
    contexts = empty = 0
    for old in range(-1, 2*n):
        source = (1 << (2*n))-1 if old < 0 else raw_adj[old//2]
        for ban in [0] + raw_names:
            menu = source & ~ban
            kept = menu & gold
            assert kept.bit_count()*2 == menu.bit_count()
            assert (kept | (kept << 1)) == menu
            if menu:
                winner = kept & -kept
                assert winner & menu and winner & gold
            else:
                empty += 1
            contexts += 1
    return dict(raw_contexts=contexts, empty=empty)


def masks(m):
    n = 4*m
    def choices(negative):
        r = []
        for i in range(n):
            c = 1 + ((i % 4) % 3)
            fallback = unite({4,5,6} - {3+c})
            base = unite({1,2} if negative and c == 3 else {0,c})
            r += [fallback | base, fallback]
        return r
    pos, neg = choices(False), choices(True)
    pairs = 0
    for x, y in combinations_with_replacement(range(2*n), 2):
        assert (pos[x] & pos[y]).bit_count() == (neg[x] & neg[y]).bit_count() > 0
        pairs += 1
    def lumped_count(row):
        dp = Counter({255:1})
        for i in range(n):
            z = Counter()
            for prior,count in dp.items():
                for j in (0,1):
                    z[prior & row[2*i+j]] += count
            dp = z
        return dp
    a, b = lumped_count(pos), lumped_count(neg)
    assert a == {0:(1 << n)-1, 1:1} and b == {0:1 << n}
    assert all((v & 1) == (1 - (i & 1)) for i,v in enumerate(pos))
    brute = 0
    if m == 4:
        for support in range(1 << n):
            p = q = 255
            for i in range(n):
                r = 2*i + (support >> i & 1)
                p &= pos[r]
                q &= neg[r]
            assert p == int(not support) and not q
            brute += 1
    return dict(prefix_pair_tests=pairs, raw_supports=1 << n, enumerated=brute,
                positive_pass=1, negative_pass=0)


def necessary(m, occ, adj, h, p):
    """Classify internal-day image sets by two independent local tests."""
    n = 4*m
    full = (1 << n)-1
    def robust(rows):
        if not rows:
            return False
        common = -1
        for i in bits(rows):
            common &= occ[i]
        return common == 0
    def neighbors(rows):
        block = full
        for i in bits(rows):
            block &= adj[i]
        return block
    edge_prev = {}
    for i in range(n):
        for j in bits(adj[i]):
            if i >= j:
                continue
            e = (1 << i) | (1 << j)
            c = neighbors(e)
            if i//4 == j//4:
                assert c == p[(i//4-1) % m][(i//2) % 2]
            else:
                end = j if ((i//4+1) % m == j//4) else i
                assert c == 1 << (end ^ 1)
            assert not robust(c)
            edge_prev[e] = c
    # Exhaust all possible answer sets of one nonempty morning key.
    blocks = set()
    local = 0
    for neighbors_i in adj:
        for r in subsets(neighbors_i):
            ok = robust(r)
            assert ok == any(adj[i] & r for i in bits(r))
            if ok:
                blocks.update(subsets(neighbors(r)))
            local += 1
    pgroups = {g for row in p for g in row}
    assert blocks == pgroups | {1 << i for i in range(n)}
    # First test: T subset of two P groups, B robust. Enumerate all edge pairs.
    admissible = {x | y for x,y in combinations_with_replacement(blocks, 2)}
    filtered = {}
    cases = 0
    for e, f in combinations_with_replacement(edge_prev, 2):
        cases += 1
        t = e | f
        b = edge_prev[e] | edge_prev[f]
        if robust(b) and t in admissible:
            assert t not in filtered
            filtered[t] = b
    layers = [15 << (4*t) for t in range(m)]
    expected = {x:layers[t-1] for t,x in enumerate(layers)}
    assert filtered == expected
    # Second test: no chosen answer edges. Inspect key groups directly.
    image_test = {}
    next_ok = {g:neighbors(g) for g in blocks}
    for domain in admissible:
        if not robust(domain):
            continue
        possible = [g for g, y in next_ok.items() if robust(domain & y)]
        cover = 0
        for x,y in combinations_with_replacement(possible,2):
            if robust(x|y):
                cover |= x|y
        if cover:
            image_test[domain] = cover
    assert image_test == expected
    for t,x in enumerate(layers):
        assert all(neighbors(p[t][b]) == h[(t+1) % m][b] for b in (0,1))
    return dict(nonempty_local=local, key_blocks=len(blocks), edge_pairs=cases,
                candidate_images=len(admissible), forced_images=len(image_test))


def fast(m, names, adj, h):
    count = 0
    for yesterday in range(-1, 4*m):
        phase = 0 if yesterday < 0 else (yesterday//4+1) % m
        key = 0 if yesterday < 0 else yesterday % 2
        for ban in [0]+names:
            possible = h[phase][key] & ~ban
            assert possible
            answer = possible & -possible
            assert not (answer & ban)
            if yesterday >= 0:
                assert answer & adj[yesterday]
            count += 1
    return count


def archive(m, names, p):
    # Decision tree leaf stores type. The actual injection id follows from key.
    def split(group):
        z = group & -group
        return (z,split(group ^ z),z.bit_length()-1) if z != group else z.bit_length()-1
    groups = [p[t][0] | (1 << (4*((t+2)%m)+3)) for t in range(m)]
    residual = [4*t+1 for t in range(m)]
    groups.extend(unite(residual[k:k+2]) for k in range(0,m,2))
    assert set(groups) <= set(names) and sum(groups) == (1 << (4*m))-1
    tree = split(groups[-1])
    for group in reversed(groups[:-1]):
        tree = (group,tree,split(group))
    depth = Counter()
    allowed = set(names)
    for rid in range(8*m):
        i, variant = divmod(rid,2)
        key = i%2 ^ variant
        depth_now, node = 0, tree
        while isinstance(node,tuple):
            query,no,yes = node
            assert query in allowed
            node = yes if query >> i & 1 else no
            depth_now += 1
        assert 2*node+(key ^ (node%2)) == rid
        depth[depth_now] += 1
    s = (3*m+1)//2
    assert max(depth) == s and sum(depth.values()) == 8*m
    direct = None
    if m == 4:
        @cache
        def fits(rows, d):
            if rows.bit_count() <= 1:
                return True
            if rows.bit_count() > min(1 << d, 1+3*d):
                return False
            options = sorted({rows & c for c in names} - {0,rows}, key=int.bit_count,reverse=True)
            return any(fits(rows ^ z,d-1) and fits(z,d-1) for z in options)
        all_rows = (1 << (4*m))-1
        assert not fits(all_rows,s-1) and fits(all_rows,s)
        direct = s
    return dict(archive_injections=sum(depth.values()), slow_max=max(depth),
                minimax_m4=direct)


def check(m):
    assert m >= 4
    names, occ, adj, h, p = make_ring(m)
    return dict(m=m, names=len(names), **static(m,names,adj), **masks(m),
                **necessary(m,occ,adj,h,p), fast_cases=fast(m,names,adj,h),
                **archive(m,names,p))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions required")
    parser = ArgumentParser()
    parser.add_argument('sizes',nargs='*',type=int,default=[4,5,6,7,8,9,12,16,20])
    print(json.dumps([check(m) for m in parser.parse_args().sizes],indent=2))
