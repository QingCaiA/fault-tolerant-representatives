"""Direct enumeration from original jobs and slots."""
from itertools import product, combinations

def check(first,second,third,T,K):
    rows=[''.join(r) for r in product(first,second,third) if len(set(r))==3]
    cols=list(product('AB',['*']+sorted(set(''.join(rows)))))
    allowed={r:sum(1<<i for i,(p,z) in enumerate(cols) if p in first[r[0]] and z not in r)
             for r in rows}
    def good(t):
        a=0
        for r in t:
            a |= allowed[r]
        return a==(1<<len(cols))-1
    if not good(T) or not good(K) or set(T)&set(K):
        raise ValueError('menus')
    k=len(K)
    if any(good(t) for t in combinations(rows,k-1)):
        raise ValueError('minimum')
    pool=T[1:]+K
    solutions=[set(t) for t in combinations(pool,k) if good(t)]
    if solutions != [set(K)]:
        raise ValueError('exchange')
    print(len(rows),k,sum(good(t) for t in combinations(rows,k)),len(solutions))

check({'2':'A','3':'B','4':'AB'},'123','014',
      ['431','231','420','310'],['421','230','410','320'])
check({'0':'AB','2':'A','5':'A','3':'B','4':'B'},'01','1234',
      ['314','012','302','504','214'],['312','301','402','203','514'])
