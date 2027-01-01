"""Recheck the labelled survivors in Volume II, Lemma 5.3 (six slots).
Standalone audit, Python 3.11 standard library. Run without -O.
This audits the existing finite list. It does not prove its completeness by hand.
The initial defect is 01 in X. Good groups Y and Z start at 23 and 45.
Bit i of an edge mask is the i-th pair in lexicographic order, starting at zero.
"""
from itertools import combinations, permutations, product

if not __debug__:
    raise SystemExit("Please run without -O.")
V = tuple(range(6))
E = list(combinations(V, 2))
bit = {(a,b): 1 << i for i,p in enumerate(E) for a,b in permutations(p)}
chains = {(bit[a,b] | bit[b,c] | bit[c,d],bit[a,d])
          for a,b,c,d in permutations(V, 4)}
graphs = [m for m in range(1 << len(E))
          if all(m & path or not (m & end) for path,end in chains)]
xs = [x for x in graphs if not (x & bit[0,1]) and
      all(x & (bit[0,i] | bit[1,i]) for i in range(2,6))]
ys = [y for y in graphs if y & bit[2,3]]
zs = [z for z in graphs if z & bit[4,5]]

def splits(slots):
    return set(tuple(bit[p[i],p[i+1]] for i in range(0,len(p),2))
               for p in permutations(slots))
xy,xz,full = splits((0,1,2,3)),splits((0,1,4,5)),splits(V)
survivors = set()
screened = 0
for x in xs:
    y0 = [y for y in ys if not any(x&a and y&b for a,b in xy)]
    z0 = [z for z in zs if not any(x&a and z&c for a,c in xz)]
    screened += len(y0)*len(z0)
    for y,z in product(y0,z0):
        if not any(x&a and y&b and z&c for a,b,c in full):
            survivors.add((x,y,z))

# Preserve the role of the defective pair. A permutation exchanging the two
# good pairs also exchanges their graphs. Keep all three graph identities otherwise.
group = [p for p in permutations(V)
         if set(p[:2])=={0,1} and set(p[2:4]) in ({2,3},{4,5})]
def relabel(t,p):
    x,y,z = [sum(bit[p[a],p[b]] for a,b in E if g & bit[a,b]) for g in t]
    return (x,z,y) if p[2]>=4 else (x,y,z)

def certificates(t):
    # Search the bits directly, without using the manuscript's reconstruction formulas.
    for tail in product((0,1),repeat=5):
        b = (0,)+tail
        h = (1^b[1],b[2]^b[3],b[4]^b[5])
        if all(bool(g & bit[u,v]) == ((b[u]^b[v])==k)
               for g,k in zip(t,h) for u,v in E):
            for j in (1,2):
                total = sum(b[:2])+sum(b[2*j:2*j+2])
                assert 0 < total < 4
                assert not (h[0] or h[j]) or total==2
            yield ''.join(map(str,b)),''.join(map(str,h))

assert (len(graphs),len(xs),len(ys),len(zs),len(full)) == (924,194,681,681,90)
assert (screened,len(survivors),len(group)) == (18256,17,16)
print("Candidate triples:",len(xs)*len(ys)*len(zs))
print("After pair tests:",screened," Labelled survivors:",len(survivors))
remaining = set(survivors)
sizes = []
while remaining:
    rep = min(remaining)
    orbit = {relabel(rep,p) for p in group}
    assert orbit <= remaining
    for member in orbit:
        assert len(list(certificates(member)))==1
    sizes.append(len(orbit))
    remaining -= orbit
    print("Masks:",rep,"size:",len(orbit),"bits and modes:",next(certificates(rep)))
assert sorted(sizes)==[1,2,2,4,8]
print("Orbit sizes:", sorted(sizes), " All labelled XOR tests passed.")
