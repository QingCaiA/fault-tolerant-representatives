from itertools import product
from collections import Counter

def verify(m,n):
    ordinary = []
    R = range(3)
    for family, k in [('X',m),('Y',n)]:
        for i in range(k):
            for x,c,v in product((0,1),repeat=3):
                if c+x<=1 and (i!=0 or not c) and (i!=k-1 or c+x==1):
                    ordinary.append(((family,i),(x,c,v)))
    for family,k in [('B',m), ('C',n),('H',m)]:
        for i in range(k):
            for z in ([0,1] if family!='H' else [None]):
                ordinary.append(((family,i),z))
    labels = set(ordinary) | { (('*',-1),p) for p in ordinary }
    d=len(labels)*4*9
    assert d==72*(9*m+8*n-8)
    H = {(t,k,a,g,q) for t,k,a,g,q in product(range(4),range(m),R,R,range(-1,n))}
    def plan(day):
        now={}
        for family,k,copy in [('X',m,'B'),('Y',n,'C')]:
            for i in range(k):
                x,c,v = int(day%k==i), int(day%k<i), int((day-1)%k<i)
                now[family,i]=(x,c,v)
                now[copy,i]=int((day-1)%k==i)
        for i in range(m):
            now['H',i]=None
        return now
    def key(role,z,day):
        r,i=role
        if r=='B': return ('P' if z else 'F',i)
        if r=='C': return ('G' if z else 'Q',i)
        if r=='H':
            return ('Q',(day-1)%n) if i==(day-1)%m else ('P',i)
        return role
    phases=set()
    seen=set()
    for day in range(1,4*m*n+1):
        src, dst = plan(day-1), plan(day)
        roles = set(dst)
        assert set(dst.items())<=labels
        phase = day%4,tuple(sorted(dst.items()))
        assert phase not in phases
        phases.add(phase)
        assert len({key(r,z,day) for r,z in dst.items()})==len(roles)
        for r,z in src.items():
            assert (('*',-1),(r,z)) in labels
            f,i = r
            if f in ('X','Y'):
                k,copy = (m,'B') if f=='X' else (n,'C')
                nxt = f,(i+1)%k
                x,c,v=z
                assert dst[r][2]==c
                assert dst[nxt][0]==x
                assert i==k-1 or dst[nxt][2]==c+x
                assert dst[copy,i]==x
        for i,a,g in product(range(m),R,R):
            sym,k=key(('H',i),None,day)
            seen.add((day%4,i,a,g,k if sym=='Q' else -1))
    assert seen==H
    print('columns',m,n,'classes',d,'kept',d+len(H)-36*m,'phases',len(phases),'H variants required',len(seen))

verify(3,5)
verify(5,7)
verify(3,7)
