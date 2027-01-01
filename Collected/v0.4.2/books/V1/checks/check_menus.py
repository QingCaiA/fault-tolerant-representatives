"""Finite cross-checks for Resource Allocation and Matching I. Run with assertions enabled."""
if not __debug__:
    raise RuntimeError("Run without -O.")
from itertools import combinations,product
def minimal(m):
    w=[int(x) for x in '0011'*m+'2233'*(m-1)+'223']
    L=len(w)
    steps=[e for e in range(1,L) if all(w[i] != w[(i+e)%L] for i in range(L))]
    sols={frozenset()}
    for i,j in enumerate(w):
        for t in range(j):
            options={e for e in steps if e<=i and w[i-e]==t}
            pool={s|{e} for s in sols for e in options}
            sols={s for s in pool if not any(z<s for z in pool)}
    M=4*m
    expected={frozenset((2,M-1,M+1))}
    expected.update(frozenset((2,M-2,M,M+1+4*j)) for j in range(m))
    expected.update(frozenset((2,4*i+2,M-1,M,M+1+4*j)) for i in range(1,m-1) for j in range(1,i+1))
    assert sols==expected
    return sols
for m in range(3,13):
    print('transversals',m,len(minimal(m)))
def lex(m,s,t,bad=False):
    M=4*m
    private={2,M-2,M-1,M,M+1}
    choices=sorted(minimal(m),key=lambda c:(len(c), (max(c) if bad else -max(c)) if len(c)==4 else (max(c)-sorted(c)[1]!=M-1,max(c))))
    labels=sorted({(i if e in private else -1,e) for i in range(s) for c in choices for e in c})
    rows=[[(c,sum(1<<labels.index((i if e in private else -1,e)) for e in c)) for c in choices] for i in range(s)]
    winners=set()
    n=0
    for size in range(t+1):
        for f in combinations(range(len(labels)),size):
            n+=1
            mask=sum(1<<x for x in f)
            menus=[[r for r in board if not r[1]&mask] for board in rows]
            if not all(menus): continue
            # Find the first tuple attaining the sum of separate minimum costs.
            # Failure of this assertion would refute simultaneous attainment.
            used=0
            ans=[]
            for menu in menus:
                c,z=next(r for r in menu if not used&r[1])
                assert len(c)==len(menu[0][0])
                used|=z
                ans.append(c)
            winners.add(tuple(ans))
    print('m,s,t,bad,columns,winners',m,s,t,bad,n,len(winners))
    return len(winners)
assert lex(3,1,2)==4
assert lex(3,1,2,True)==5
assert lex(7,4,4)==136
def graph():
    edges=[(0,1),(2,3)]
    for i,(x,y) in enumerate(product((0,1),(2,3)),4):
        edges.extend([(x,i),(i,y)])
    nb=[{i} | {x for e in edges if i in e for x in e} for i in range(8)]
    for values in [(0,2),(0,1,2)]:
        print('domination',values,min(sum(z) for z in product(values,repeat=8) if all(sum(z[i] for i in s)>=2 for s in nb))/2)
graph()
def coordinated():
    M=28
    private={2,26,27,28,29}
    moves=minimal(7)
    labels=sorted({(i if e in private else -1,e) for i in range(4) for c in moves for e in c})
    def mask(i,c):
        return sum(1<<labels.index((i if e in private else -1,e)) for e in c)
    table=set()
    for pat in product('SUV',repeat=4):
        f,g=pat.count('U'),pat.count('V')
        if f+2*g>4:continue
        a=f+g
        for z in range(5-f-2*g if a else 1):
            idx=list(range(1+z*a,1+(z+1)*a))
            assert not a or max(idx)<=6-int(not f)
            low=iter(idx[:g])
            high=iter(idx[g:])
            row=[]
            for typ in pat:
                if typ=='S': c={2,27,29}
                elif typ=='U': c={2,26,28,29+4*next(high)}
                else:
                    j=next(low)
                    c={2,4*j+2,27,28,29+4*j}
                assert c in moves
                row.append(frozenset(c))
            masks=[mask(i,c) for i,c in enumerate(row)]
            assert all(not (x&y) for x,y in combinations(masks,2))
            table.add((sum(map(len,row)),sum(masks)))
    assert len(table)==98
    local=[sorted((len(c),mask(i,c)) for c in moves) for i in range(4)]
    n=0
    for k in range(5):
        for f in combinations(range(len(labels)),k):
            ban=sum(1<<x for x in f)
            lower=sum(next((cost for cost,s in menu if not ban&s),100) for menu in local)
            if lower<100:
                n+=1
                assert min(cost for cost,s in table if not ban&s)==lower
    print('coordinated rows, feasible columns',len(table),n)
coordinated()
