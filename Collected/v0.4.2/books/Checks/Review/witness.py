"""Short witnesses and the explicit IV/E and III/T2 comparisons. No imports from the book."""
from itertools import product,combinations
from fractions import Fraction as Q
from functools import lru_cache
from collections import Counter
if not __debug__:raise RuntimeError("Enable assertions")
def empty_case():
    # LP in E.7. With this candidate the minimum-price tests pass but
    # the opening equations x=2 and x=1 cannot both hold.
    S=[set(),{'z'}]
    w=[sum(not a&b for a in S) for b in (set(),{'z'})]
    assert w==[2,1]
    assert all(not S[0]&b for b in (set(),{'z'}))
    print('E.7 incompatible opening equations',w)
def isolated():
    # The common main block is any fixed P_1^3. 16 H names and 10 F names
    # are fixed as well. Record only the two remaining F names.
    delta={'ab':1,'cd':1,'ac':-1,'bd':-1}
    assert 16+14>29
    assert sum(delta.values())==0
    for q in 'abcd':
        assert sum(v for pair,v in delta.items() if q in pair)==0
    print('III.17 isolated perturbation, zero total and all singleton changes')
def fourdays():
    allwords=[w for w in product('hr',repeat=4) if sum(x!=y for x,y in zip(w,w[1:]))==1]
    assert len(allwords)==6
    # Enumerate Pareto-minimal choices per public node by maximising daily
    # intersections. Unreported future and observed history are kept apart.
    def solve(w,u,lag):
        @lru_cache(None)
        def game(h,prev,words):
            if h==4:return 0
            groups={}
            for seq in words:groups.setdefault(seq[:max(0,h+1-lag)],[]).append(seq)
            actions={'X':1,'Y':1,'W':w,'U':u}
            def answer(possible):
                return min(c+game(h+1,r,tuple(possible)) for r,c in actions.items()
                       if not (prev==r=='U') and all((r,s[h]) not in [('X','h'),('Y','r')] for s in possible))
            return max(map(answer,groups.values()))
        return game(0,'',tuple(allwords))
    vals={(w,u):[solve(w,u,l) for l in (0,1,4)] for w,u in ((8,3),(5,5),(8,5))}
    assert list(vals.values())==[[4,15,22],[4,16,20],[4,19,26]]
    print('III.T1',vals)
def calendar():
    # y means previous row. State (phase,y) at the start of the night.
    transitions={'IJ':('AD','BC','AC'),'JH':('AB','CD','AD'),
                 'IH':('AB','CD','AC'),'HI':('AB','BD','AB'),
                 'RR':('AB','CD','AB')}
    dom={'R':'ABCD','I':'ABD','J':'ABC','H':'ACD'}
    def check(p):
        if p==1:ph='R'
        else:
            b=next(j for j in range(3) if (p-2*j)%3==0 and 2*j<=p)
            ph='IJH'*((p-2*b)//3)+'IH'*b
        assert len(ph)==p
        adj={};active={(0,x) for x in dom[ph[0]][:2]}
        for t,src in enumerate(ph):
            dst=ph[(t+1)%p]
            group,l,r=transitions[src+dst]
            assert len(set(group))==2
            for y in dom[src]:
                candidates=l if y in group else r
                assert y not in candidates and set(candidates)<=set(dom[dst])
                adj[t,y]={((t+1)%p,next(x for x in candidates if x!=ban)) for ban in '-ABCD'}
        while True:
            r=active|set.union(*(adj[x] for x in active))
            if r==active:break
            active=r
        # max-plus path recursion from each source, all closed walks of length
        # up to number of vertices suffice for the maximum cycle mean.
        best=Q(0)
        for x in active:
            paths={x:0}
            for t in range(1,len(active)+1):
                nxt={}
                for y,c in paths.items():
                    for z in adj[y]:nxt[z]=max(nxt.get(z,-1),c+(z[1]=='D'))
                if x in nxt:best=max(best,Q(nxt[x],t))
                paths=nxt
        assert best==(Q(1,2) if p==1 else Q((p+2)//3,p))
        return str(best)
    print('III.T2 worst means of displayed programs, p=1..12', [check(p) for p in range(1,13)])
def diagonal():
    chosen=[(a,b) for a,b in product((0,1),repeat=2) if a==b]
    assert len(chosen)==2 and {sum(x==v for x,y in chosen) for v in (0,1)}=={1}
    H={i for i in (0,1) if ({0,1}|{0})-{i}}
    assert H=={0,1}
    print('I.7 local weights (1,1), one root row must weigh 2. II.12 H=D')
empty_case();isolated();diagonal();fourdays();calendar()
