"""Check the local ordinary kernel dimension and full augmented rank
independently by eigenspaces, with integer arithmetic modulo a prime."""
from itertools import product
from math import comb,prod
prime=1009
def rank(rows):
    pivots={}
    for v in rows:
        for i in range(len(v)):
            if not v[i]%prime:continue
            if i not in pivots:
                a=pow(v[i],-1,prime)
                pivots[i]=[a*x%prime for x in v]
                break
            v=[(x-v[i]*y)%prime for x,y in zip(v,pivots[i])]
    return len(pivots)
for r,m in [(2,4),(7,3)]:
    # c=0 means no color, j=0 spanning board takes e.
    orders=[(q,c,(not c or not j),tuple(1-q*(i==1)+(j==i) for i in range(1,r+1))) for q,c,j in product(range(2),range(m+1),range(r+1)) if c+j]
    ordinary=[x for x in orders if not x[0]]
    rank0=rank1=cols=augcols=0
    for d0,n in product(range(2),range(r)):
        signs=[d0]+[1]*n+[0]*(r-1-n)
        copies=2**(d0+n)*comb(r-1,n)
        def matrix(y,x):
            if (x[2] and y[2]) or (x[1] and x[1]==y[1]):return 0
            return prod((0 if a==b==2 else -1 if d else 2) if a==b else 1
                        for a,b,d in zip(y[3],x[3],signs))
        active=[x for x in orders if x[3][0] or not d0]
        block=[[matrix(y,x) for x in active] for y in ordinary]
        N=[[b for b,x in zip(line,active) if not x[0]] for line in block]
        tests=block.copy()
        events=[lambda x:sum(x[3])+bool(x[1])+x[2]]+[lambda x,k=k:int(x[1]==k) for k in range(1,m+1)]
        for e in events:
            tests.extend([[e(x)*b for x,b in zip(active,line)] for line in block])
        rank0+=copies*rank(N)
        rank1+=copies*rank(tests)
        cols+=copies*len(ordinary)
        augcols+=copies*len(active)
    print((r,m),'ordinary',rank0,cols,'augmented',rank1,augcols)
    assert rank0+3**r==cols
    assert rank1==augcols
