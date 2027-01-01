"""Section 10.7. Enumerate actual requests, candidate subtables and adaptive trees."""
from itertools import product,combinations
from functools import lru_cache
from witness import inspect
def require(x):
    if not x:raise ValueError('Counterexample to the worked table')
items=(0,2,8,10,4)
attrs={w:(int(bool(w&6)), int(bool(w&12))) for w in items}
tests=list(product((None,0,1),repeat=2))
def answers(rows):
    return [any(attrs[x][0]!=d and attrs[x][1]!=f for x in rows) for d,f in tests]
@lru_cache(None)
def tree(rows,t):
    if len(rows)<=1:return True
    return t>0 and any(all(tree(tuple(x for x in rows if ((x>>bit)&1)==b),t-1)
                             for b in (0,1)) for bit in range(8))
def states(rows):
    if tree(rows,2):return 1
    for k in range(1,len(rows)):
        for xs in combinations(rows,k):
            if tree(xs,2) and tree(tuple(x for x in rows if x not in xs),2):return 2
    raise ValueError(rows)
for m in items:
    w=f'{m:08b}'
    ok,tab=inspect(w)
    require(ok and tab[0]==('0'+w,'','0'))
valid=[r for k in range(6) for r in combinations(items,k) if answers(r)==answers(items)]
mins=[r for r in valid if len(r)==len(valid[0])]
require(mins==[(0,2,8,10),(0,2,8,4)])
require([states(r) for r in mins]==[1,2])
print('5 bookings, 9 requests, 32 subtables. Minimum tables:',len(mins))
for r in mins:
    print(' '.join(f'{m:08b}' for m in r), 'states =',states(r))
