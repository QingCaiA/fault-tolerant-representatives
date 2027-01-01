"""Direct enumeration, separate from the normalized mask proof in the text.
All tests use integers. Run with Python 3.10 or newer, no extra packages.
"""
from itertools import product, combinations
from functools import lru_cache
from collections import Counter
from fractions import Fraction as F
import json

V = range(5)
def check(ok, *data):
    if not ok: raise ValueError(data)

def near(i,j):
    return (i-j)%5 in (0,1,4)

def vertex_pair(v):
    return {v,(v-1)%5}

def transfers():
    # All maps from a variable one-edge input to old and new binary outputs.
    words = list(product(range(2),repeat=5))
    good = 0
    for f,g in product(words,repeat=2):
        possible = any(tuple(p[x] for x in f)==g for p in product(range(2),repeat=2))
        fibers = all(f[x]!=f[y] or g[x]==g[y] for x,y in combinations(V,2))
        check(possible==fibers)
        good += possible
    check(good==124)
    lines = [t for t in product(V,repeat=5) if all(not near(t[i-1],t[i]) for i in V)]
    check(len(lines)==10)
    check(all(sum(x==y for x,y in zip(u,v))<2 for u,v in combinations(lines,2)))
    def separates(p,q,f):
        return {f[i] for i in vertex_pair(p)}.isdisjoint(f[j] for j in vertex_pair(q))
    def both(a,b):
        return all(any(separates(a[j-1],a[j],f) and separates(b[j-1],b[j],f)
                       for f in words) for j in V)
    pairs={tuple(sorted((p,q))) for p,q in combinations(lines,2) if both(p,q)}
    check(len(pairs)==10)
    check(not any(all(tuple(sorted(e)) in pairs for e in combinations(t,2))
                  for t in combinations(lines,3)))
    return dict(binary_comparisons=1024,factorable=good,lines=len(lines),
                compatible_pairs=len(pairs),compatible_triples=0)

sub = [s for k in range(1,6) for s in combinations(V,k)]
def legal(a,b):
    return all(sum((i-e)%5<2 for i in a+b)<=2 for e in V)
nbs = {a:[b for b in sub if legal(a,b)] for a in sub}
cliques = [s for s in sub if all(near(i,j) for i,j in combinations(s,2))]

def patterns():
    for a in sub:
        for b in nbs[a]:
            for c in nbs[b]:
                for d in nbs[c]:
                    for e in nbs[d]:
                        if a in nbs[e]: yield a,b,c,d,e

def orbit(t):
    for dr,dc,r,c in product((-1,1),(-1,1),V,V):
        yield tuple(tuple(sorted((dc*j+c)%5 for j in t[(dr*i+r)%5])) for i in V)

def display(t):
    return ' '.join(''.join(map(str,s)) for s in t)

def grid(t):
    points=[(i,a) for i,row in enumerate(t) for a in row]
    links=[set() for _ in points]
    across=[set() for _ in points]
    for p,q in combinations(range(len(points)),2):
        i,a=points[p]
        j,b=points[q]
        if near(i,j) and near(a,b):
            links[p].add(q)
            links[q].add(p)
            if i!=j:
                across[p].add(q)
                across[q].add(p)
    return points,links,across

def row_price(l,s,r):
    u=[x for x in s if all(not near(x,y) for y in l+r)]
    check(all(near(x,y) for x,y in combinations(u,2)))
    add=0 if not u else 1 if any(near(x,y) and x!=y for x in u for y in s) else 5
    return 4*len(s)+add

def minimum(links,costs,pair):
    # Direct search over disjoint pairs and singletons.
    @lru_cache(None)
    def visit(rest):
        if not rest:return 0
        i=min(rest)
        tail=rest-{i}
        return min([costs[i]+visit(tail)]+[pair+visit(tail-{j}) for j in links[i]&tail])
    return visit(frozenset(range(len(links))))

@lru_cache(None)
def third_row(row):
    _,links,_=grid(row)
    return minimum(links,[1]*len(links),1)

def third(t):
    # In each nonempty cell pick a nonempty subset of third letters.
    # Independently of the transversal argument, enforce all cross-row
    # separations and the within-row square tests, then cover by matched pairs.
    pts,g,h=grid(t)
    assigned={}
    order=[]
    while len(order)<len(pts):
        left=set(range(len(pts)))-set(order)
        order.append(max(sorted(left),key=lambda i:(bool(h[i]),len(h[i]&set(order)),
                                                    len(h[i]),len(g[i]&set(order)))))
    def visit(k):
        if k==len(pts):
            rows=[[() for _ in V] for _ in V]
            for i,(r,c) in enumerate(pts): rows[r][c]=assigned[i]
            yield sum(third_row(tuple(row)) for row in rows)
            return
        i=order[k]
        for v in cliques if h[i] else sub:
            if any(assigned[j] not in nbs[v] for j in g[i]&assigned.keys()):continue
            if any(near(x,y) for j in h[i]&assigned.keys() for x in v for y in assigned[j]):continue
            assigned[i]=v
            yield from visit(k+1)
            del assigned[i]
    histogram=Counter(visit(0))
    check(histogram and max(histogram)<=11,t,histogram)
    return dict(count=sum(histogram.values()),largest=max(histogram),histogram=dict(sorted(histogram.items())))

def enumerate_all():
    # Read every labelled pattern. Use symmetry only after computing all prices.
    raw=Counter()
    seen=set()
    orbits=Counter()
    hard=[]
    for t in patterns():
        price=sum(row_price(t[i-1],t[i],t[(i+1)%5]) for i in V)
        raw[price]+=1
        if price<=44 or t in seen:continue
        images=set(orbit(t))
        seen.update(images)
        orbits[price]+=1
        p,g,h=grid(t)
        check(price==minimum(g,[4 if l else 9 for l in h],9))
        if len(p)==5:
            check(price==45 and len(images)==10 and all(not l for l in g))
            continue
        hard.append(dict(shape=display(t),price=price,orbit=len(images),**third(t)))
    check(sum(raw.values())==233285 and len(hard)==5 and sum(orbits.values())==6)
    check(sum(size for price,size in raw.items() if price>44)==len(seen))
    return dict(labelled=sum(raw.values()),by_price=dict(sorted(raw.items())),
                above44_orbits=dict(sorted(orbits.items())),hard=hard)

def manuscript():
    # Check the normalization counts and the explicit transversals in the proof.
    def mask(row): return sum(1<<x for x in row)
    counts=Counter()
    over=set()
    for a,b in ((4,4),(4,8),(4,12),(12,12)):
        left,right=([i for i in sub if mask(i)==m][0] for m in (a,b))
        for x in set(nbs[left])&set(nbs[right]):
            if 0 not in x: continue
            for c,d in product(nbs[left],nbs[right]):
                if d not in nbs[c]:continue
                counts[a,b]+=1
                t=(x,left,c,d,right)
                if sum(row_price(t[i-1],t[i],t[(i+1)%5]) for i in V)>44:
                    over.add((mask(x),a,mask(c),mask(d),b))
    check(list(counts.values())==[1600,1304,240,80])
    expected={(1,4,16,2,8),(19,12,18,18,12)}
    for c,d in ((4,27),(5,26),(10,21),(11,20)):
        expected.update([(27,4,c,d,4),(27,4,d,c,4)])
    check(over==expected)
    rows=[
        ('0134 2 2 0134 2','12212 12232 32212 32232'),
        ('0134 2 02 134 2','12212 32212'),
        ('0134 2 13 024 2','12122 32122'),
        ('0134 2 013 24 2','12122 32122'),
        ('014 23 14 14 23','12112 43443'),
        ('02 02 134 02 134','00401 00101 22121 22321')]
    for index,(shape,picks) in enumerate(rows):
        t=[tuple(map(int,s)) for s in shape.split()]
        pts,_,edges=grid(t)
        picks=[tuple(map(int,s)) for s in picks.split()]
        for v in picks:
            check(all(v[i] in t[i] and near(v[i],v[i-1]) for i in V))
        if index!=4:
            check(all(sum(x==y for x,y in zip(v,w))>=2 for v,w in zip(picks,picks[1:])))
        if index==5:
            check({v[2] for v in picks}>={3,4})
        else:
            for i,row in enumerate(t):
                if row==(0,1,3,4):check({v[i] for v in picks}=={1,3})
                elif row==(0,1,4):check({v[i] for v in picks}=={1,4})
                else:check(all(edges[p] for p,(j,_) in enumerate(pts) if j==i))
    return dict(batches=list(counts.values()),excess=len(over),rows=len(rows))

def constants():
    q,R,G=F(65,64),F(223607,100000),F(50059,50000)
    check(2*q<=R and 3*q*F(18,25)<=R and 5<R*R)
    prices=[(a,b) for a,b in product(range(5),range(12)) if 9*a+4*b<=44]
    check(all(q*(a*R+b)<=R**3 for a,b in prices))
    d=F(7,2)
    price=10/d**2+sum((5/d)**l for l in range(1,6))/100
    check(price<1 and G**300*70<=min(100,q**300))
    check(5*G/R>=F(22387,10000) and F(22387,10000)**560>5**280*F(25,18)**2)
    return dict(bills=len(prices),parse=str(price),base=str(5*G/R),lower='22387/10000',density='1/280')

if __name__=='__main__':
    print(json.dumps(dict(transfer=transfers(),classification=enumerate_all(),proof=manuscript(),
                          comparison=constants()),indent=2))
