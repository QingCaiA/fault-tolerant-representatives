"""Enumerate the tight two-level examples, including the enlarged-pool failure."""
from itertools import combinations

def inspect(b,strong):
    if strong:
        m=(b+1)//2
        base=set(range(b))
        rows=[(base,2)]
        h=b
    else:
        m=(b+2)//2
        rows=[]
        h=m
    for i in range(m):
        rows.append(((set(range(m))-{i})|set(range(h,h+b+1-m)),1))
        h+=b+1-m
    # Test all small hitting sets against the nested original families.
    X=set()
    for p in range(1,2+int(strong)):
        group=[s for s,kind in rows if kind>=p]
        for size in range(4-p):
            for q in combinations(range(h),size):
                if all(set(q)&s for s in group):
                    if size!=3-p:
                        raise ValueError('criticality')
                    X.update(q)
    expected=b+(b+1)**2//4 if strong else (b+2)**2//4
    if len(X)!=h or h!=expected:
        raise ValueError("threshold",b,strong,h,len(X))
    # Below the indicated budget, keeping only alternatives loses global optimality.
    A=set(range(h,h+b))
    level=1+int(strong)
    rows+=[(A,level)]+[(A-{h}|{x},level) for x in X]
    if strong:
        rows.append((A,1))
    universe=range(h+b)
    hits=[]
    for p in range(1,level+1):
        for size in range(4-p):
            for q in combinations(universe,size):
                options=sum(1<<i for i,(s,kind) in enumerate(rows) if kind>=p and not s.intersection(q))
                if options:
                    hits.append(options)
    def minimum(skip):
        indexes=[i for i in range(len(rows)) if i!=skip]
        for k in range(len(rows)+1):
            for seq in combinations(indexes,k):
                mask=sum(1<<i for i in seq)
                if all(mask&o for o in hits):
                    return k
    old,new=minimum(-1),minimum(m+int(strong))
    if not old<new:
        raise ValueError("minimum",old,new)
    print(b,level,h,old,new)

for b in range(2,5):
    for strong in [False,True]:
        inspect(b,strong)
