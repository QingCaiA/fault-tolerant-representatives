from functools import cache
from itertools import combinations, product

def check(label, left, right, cls, sides, ban, depth, stored):
    @cache
    def archival(rows, t):
        if len(rows) <= 1:
            return True
        if t == 0:
            return False
        for z in ban:
            yes = frozenset(i for i in rows if cls[i] in z)
            if yes and yes != rows and archival(yes, t-1) and archival(rows-yes, t-1):
                return True
        return False
    d = len(sides)
    U = [set()] + ban
    vertices = [m for m in range(1 << d)
                if all(any(m & (1<<x) for x in set(range(d))-b) for b in U)]
    out = {m:set() for m in vertices}
    edges_by_code = {}
    good = 0
    for L, R in product(product(range(2),repeat=len(set(left))),product(range(2),repeat=2)):
        keys = [(L[ord(x)-ord(min(left))], R[int(y)]) for x,y in zip(left,right)]
        cells = [frozenset(j for j,k in enumerate(keys) if k == v) for v in set(keys)]
        if not all(archival(r,depth) for r in cells):
            continue
        good += 1
        partition = tuple(sorted(tuple(sorted(cls[i] for i in rows if i in stored)) for rows in cells))
        if partition in edges_by_code:
            continue
        graph = {}
        for m in vertices:
            allowed = []
            for cell in partition:
                w = [x for x in cell if m & (1<<x)]
                if w:
                    A = set.intersection(*(sides[x] for x in w))
                    allowed.extend(sum(1<<x for x in A-b) for b in U)
            graph[m] = set() if 0 in allowed else {v for v in vertices if all(v&p for p in allowed)}
            out[m] |= graph[m]
        edges_by_code[partition] = graph
    circles = [(x,y) for x in vertices for y in out[x] if x in out[y]]
    same = [(x,y) for p,g in edges_by_code.items() for x in vertices for y in g[x] if x in g[y]]
    print(label,"archive functions",good,"partitions",len(edges_by_code),"vertices",len(vertices),
          "edges",sum(map(len,out.values())),"self",sum(x in out[x] for x in vertices),
          "2step",circles[:8], "2step fixed",same[:8])
    counts=(len(vertices),sum(map(len,out.values())),sum(x in out[x] for x in vertices))
    assert counts=={'uvwxw':(4,4,1),'uvwxx':(4,2,0),'nine-0':(231,296,0),'nine-8':(231,293,0)}[label]
    if label=='nine-0':assert not same
    if label=='nine-8':assert set(same)=={(15,240),(240,15)}
    if not circles:
        U=set(vertices)
        for i in range(len(U)+1):
            if not U: 
                print("  maximum days",i)
                return
            U=set.union(*(out[x] for x in U))
        print("  longer cycle")
    if d==8:
        assert set(circles)=={(15,240),(240,15)}
        assert all(not out[y] or y in (15,240) for x in vertices for y in out[x])

tri = [set(range(3))-{x} for x in range(3)]
for l in ['uvwxw','uvwxx']:
    check(l,l,"00100",[0,1,2,0,1],tri,[{x} for x in range(3)],1,{0,1,2})

crown = [{y for y in range(8) if x//4 != y//4 and x%4!=y%4} for x in range(8)]
names = [{x} for x in range(8)] + [{x,y} for x,y in combinations(range(8),2) if y not in crown[x]]
for w in [0,8]:
    check("nine-"+str(w),"xxyzxyyzy","011001010", [*range(8),0], crown, names, 2, set(range(1,8))|{w})

def addresses(e3):
    full=set(range(8))
    f=[{4,5,6}-{i} for i in [4,5,6]]
    p=[f[x]|e for x,e in enumerate([{0,1},{0,2},e3])]
    rows=[p[2],p[0],p[1],full,full,full,full,full,f[2]]
    print(e3,"full intersections",set.intersection(*rows[:8]),set.intersection(*rows[1:]))
    return [len(rows[i]&rows[j]) for i in range(9) for j in range(i,9)]
assert addresses({0,3}) == addresses({1,2})
