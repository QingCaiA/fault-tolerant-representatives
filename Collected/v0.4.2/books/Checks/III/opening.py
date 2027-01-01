"""50盘开局补全与强迫行数。Python 3.10+ 标准库，保留断言。"""
from fractions import Fraction as Q
from itertools import product
from math import comb, prod

def verify():
    if not __debug__:
        raise RuntimeError("请启用断言")
    D, E = comb(29, 14), comb(29, 13)
    assert D*D % 36 == D*E % 36 == 0
    p = Q(D+15*E, comb(44, 14))
    param = ((2, 4), (7, 3), (7, 3))
    def local(r,m):
        alpha = Q(m-1,r-1)
        for u,j,z in product(range(2), range(r+1),range(2)):
            if j==z==0: continue
            b = Q((1 if not j else (3 if j==1 and u else 2))*m**z, 3**u)
            tau = 2*r*alpha/m if not j and not u else Q(1)
            a = [1-u*(l==1)+(l==j) for l in range(1,r+1)]
            avoid = Q(m-z,m*r)*sum(prod(Q(comb(3-v,1+(l==k)),comb(3,1+(l==k)))
                for l,v in enumerate(a)) for k in range(r))
            # Edge probabilities, then local omission probabilities.
            events = [Q(u),Q(1-u,3),Q(1,3),Q(z,m),Q(1-z),Q(j==0)]
            events += [Q(j==l,3) for l in range(1,r+1)]
            events += [Q(3-v,3) for v in a]+[Q(m-z,m),Q(z and j!=0)]
            yield u,b,tau,avoid,events

    den=total=mean=Q(0)
    low=Q(1)
    marginal=None
    for row in product(*(local(*t) for t in param)):
        borrow=sum(t[0] for t in row)
        if borrow>1: continue
        mass=prod(t[1] for t in row)
        den+=mass
        total+=mass*prod(t[2] for t in row)
        avoid=prod(t[3] for t in row)
        mean+=mass*avoid
        low=min(low,avoid)
        events=[Q(1-borrow)]+[x for t in row for x in t[4]]
        if marginal is None: marginal=[Q(0)]*len(events)
        marginal=[x+mass*y for x,y in zip(marginal,events)]
    assert den==Q(529997,3)
    K=mean/(low*den)
    assert K==Q(1916880,529997) and p*K<Q(35,1000)
    assert min(marginal)/den==Q(71096,1589991)>Q(44,1000)
    L=p*total/den
    assert L==Q(45961612655,3627425199596)<Q(13,1000)
    assert Q(14)-Q(210,44)-14*L>6 and (14-Q(210,44))/(1-L)<10
    print("PASS: K, min marginal =", K, min(marginal)/den)
    # 末组每行返回(F所取, H所漏)。行权写成 (常数, t的系数)，最后除29。
    F=[set(range(10)), set(range(10,20)), set(range(20,29))]
    H=[*map(set,F)]
    F += [set() for _ in range(9)]
    H += [{26},{27},{28}]+[set() for _ in range(6)]
    # 将三个特殊名分配成恰在两个 P 集内
    H[0], H[1], H[2] = (set(range(9))|{26,27},
                        set(range(9,18))|{27,28},set(range(18,26))|{26,28})
    for j in range(29):
        if j < 12:
            slots={j%2,4}
        elif j < 24:
            slots={5}
        else:
            slots={0,1,2,3}
        for slot in slots:
            F[6+slot].add(j)
        if j < 13:
            slots={j%2,5}
        elif j < 22:
            slots={2+(j-13)%2,4}
        elif j < 26:
            slots={0,1,4}
        else:
            slots={(j-26+1)%2,2+(j-26+1)%2}
        for slot in slots:
            H[6+slot].add(j)
    weights=[(0,1)]*3+[(4,-1)]*3+[(x,0) for x in [1,1,2,2,5,6]]
    assert tuple(map(sum,zip(*weights)))==(29,0)
    for h,f in zip(H,F):
        assert len(f)+1==len(h)<=13
    for sets,goal in [(F,(6,1)),(H,(7,1))]:
        for j in range(29):
            assert tuple(map(sum,zip(*(x for s,x in zip(sets,weights) if j in s))))==goal
    print("末组每行F取名数",[len(f) for f in F])
    print("PASS: twelve terminal rows, L =", L)
    return True

if __name__ == "__main__":
    verify()


