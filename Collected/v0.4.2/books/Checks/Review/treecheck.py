import itertools, math
from collections import Counter
from functools import lru_cache
from time import perf_counter
from incidence import trees
start=perf_counter()
if not __debug__:raise RuntimeError('Assertions required')
boxes={'A':(2059908168,2063169693),'B':(1644783792,1667462610),
       'C':(1432122426,1436569421),'D':(1326650185,1330529459),
       'E':(491577305,500149232),'q':(1885517202,1889503403),
       'r':(1661187797,1670129415),'e':(1594450958,1602331295),
       'a':(4307527340,4321793266),'b':(3982438167,3996016817),
       'j':(2512665363,2519829974),'n':(2345604755,2360405478)}
names='AAAABCDDDDDDE'
lowhigh=[(x,y) if i<5 else (-y,-x) for i,name in enumerate(names) for x,y in [boxes[name]]]
for subset in range(1,(1<<13)-1):
    assert any([sum(min(sign*x,sign*y) for i,(x,y) in enumerate(lowhigh) if subset>>i&1)>0 for sign in [-1,1]])
def relabel(p):
    return [sum(1<<p[i] for i in range(5) if (m>>i)&1) for m in range(32)]
P=[relabel(p+(4,)) for p in itertools.permutations(range(4))]
def orbit(h):
    return {(p[h[0]],p[h[-1]],*sorted(p[d] for d in h[1:-1])) for p in P}
def vectors(h):
    adj=[set() for _ in range(13)]
    edges=[(u,v) for u in range(5) for v in range(5,13) if (h[v-5]>>u)&1]
    assert len(edges)==12
    for i,j in edges:
        adj[i].add(j);adj[j].add(i)
    assert all(len(adj[i])>=2 for i in range(5))
    def component(seed,skip=None):
        conn={seed}
        while True:
            more=set.union(*(adj[z] for z in conn))-conn-{skip}
            if not more:return conn
            conn.update(more)
    assert len(component(0))==13
    coeff=[]
    for u,v in edges:
        root=component(u,v)
        coeff.append(tuple(int(i in root) for i in range(13)))
    return edges,coeff
@lru_cache(150_000)
def maxlinear(f):
    # Exact LP for low <= signed mass <= high with zero total.
    left=-sum(x for x,y in lowhigh)
    result=sum(v*x for v,(x,y) in zip(f,lowhigh))
    for v,room in sorted(((v,y-x) for v,(x,y) in zip(f,lowhigh)),reverse=True):
        t=min(room,left)
        result+=v*t
        left-=t
        if left==0:return result
    raise AssertionError
def neg(f):return tuple(-x for x in f)
def minlinear(f):return -maxlinear(neg(f))
def add(f,g):return tuple(x+y for x,y in zip(f,g))
def check(h):
    edges,cs=vectors(h)
    if any(maxlinear(f)<=0 for f in cs):return 'edge'
    labels='qrneabj'
    cands={l:[] for l in labels}
    banned={l:0 for l in labels}
    banned['e']=sum(1<<i for i,(u,v) in enumerate(edges) if u==4)
    banned['n']=sum(1<<i for i,(u,v) in enumerate(edges) if v==12)
    vals={0:(0,)*13}
    lo=[max(0,minlinear(f)) for f in cs]
    hi=[maxlinear(f) for f in cs]
    def extend(k,start,L,H):
        if L>boxes['a'][1]:return
        tags=[l for l in labels if not (k&banned[l]) and H>=boxes[l][0] and L<=boxes[l][1]]
        if tags:
            f=vals[k]
            a,b=minlinear(f),maxlinear(f)
            for tag in tags:
                x,y=boxes[tag]
                if a<=y and b>=x:cands[tag].append((k,tag))
        for i in range(start,12):
            bit=1<<i
            vals[k|bit]=add(vals[k],cs[i])
            extend(k|bit,i+1,L+lo[i],H+hi[i])
    extend(0,0,0,0)
    if not all(cands.values()):return 'missing'
    @lru_cache(None)
    def comp(u,v):
        k,la=u;m,lb=v
        a,b=boxes[la];c,d=boxes[lb]
        for g,L,H in [(vals[m],a+c,b+d),(neg(vals[m]),a-d,b-c)]:
            f=add(vals[k],g)
            if maxlinear(f)<L or minlinear(f)>H:return False
        return True
    all_edges=4095
    def collect(group,prev=(),marked=0,full=True):
        if not group:
            if marked==all_edges or not full:yield prev
            return
        for x in cands[group[0]]:
            k,l=x
            if k&marked:continue
            if prev and l==prev[-1][1] and k<=prev[-1][0]:continue
            if all(comp(x,y) for y in prev):
                yield from collect(group[1:],prev+(x,),k|marked,full)
    blocks=[]
    for group in ('n'+'j'*3,'eab','qrr'):
        opts=list(collect(group,full=group!='qrr'))
        if not opts:return 'partition'
        blocks.append(opts)
    for p0,p1,p2 in itertools.product(*blocks):
        assert any(not comp(x,y) for x,y in itertools.combinations(p0+p1+p2,2)), h
    return 'joint'
total=0
keys=set()
counts=Counter()
for h,_ in trees():
    orbit_h=orbit(h)
    k=min(orbit_h)
    assert k not in keys
    keys.add(k)
    total+=len(orbit_h)*(720//math.prod(math.factorial(c) for c in Counter(h[1:-1]).values()))
    counts[check(h)]+=1
expected=8**4*sum((-1)**j*math.comb(5,j)*(5-j)**7 for j in range(6))
assert total==expected
print('Non-isomorphic representatives:',len(keys))
print('Labelled via orbits:',total,'via bipartite Pruefer:',expected)
print('Excluded by exact projection:',counts)
assert len(keys)==6919 and total==68812800
assert counts==dict(edge=6532,partition=258,missing=111,joint=18)
