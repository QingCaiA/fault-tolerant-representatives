"""Volume III, sections 4 and 5. Independent transcription and integer checks.
A positive reweighted row remains usable at its original execution cost.
No libraries, project paths or manuscript data files are needed.
"""
from itertools import product
def audit(r):
    rows={}
    def emit(key,names,left=1,right=1):
        assert key not in rows
        R=set(names.split())
        assert len(R)==len(names.split())<=7
        R.update(key+'-'+str(i) for i in range(7-len(R)))
        rows[key]=(R,left,right)
    def x(key,bits,a,b,z,mass,side):
        s='c a%d b%d %s '%(a,b,z)+' '.join('x%d%s'%(i,c) for i,c in enumerate(bits,1))
        emit(key,s,mass if side=='L' else 0,mass if side=='R' else 0)
    ix=range(1,r+1)
    for z,mass in [('g',r*(r-1)),('h',r)]:
        x('Z'+z,'000',0,0,z,mass,'L')
        x('S'+z,'001',0,0,z,mass,'R')
    for i in ix:
        x('A%d'%i,'011',i,0,'g',r,'L')
        x('G%d'%i,'101',0,i,'g',r-1,'L')
        x('H%d'%i,'101',0,i,'h',1,'L')
        x('C%d'%i,'110',i,i,'g',r,'L')
        x('D%d'%i,'010',i,0,'g',r,'R')
        x('B%d'%i,'100',0,i,'h' if i==1 else 'g',r,'R')
        emit('Q%d'%i,'t1 t2 x30 h a%d'%i)
    for i,j in product(ix,repeat=2):
        x('F%d_%d'%(i,j),'111',i,j,'g',1,'R')
    for k in [0,1]:
        emit('P%d'%k,'x10 t2 t3 u%d'%k)
        emit('V%d'%k,'x20 t1 t3 v%d'%k)
        emit('U%d'%k,'s c u%d v%d'%(1-k,1-k))
        emit('W%d'%k,'s g a0 u%d v%d'%(1-k,k))
    emit('N','s t1 t2 t3')
    emit('T','s t1 t2 t3 x30')
    R,L,H=map(list,zip(*rows.values()))
    U=sorted(set.union(*R))
    n=len(R)
    assert n==r*r+7*r+14 and len(U)==4*r+46
    assert all(len(s)==7 for s in R) and len(set(map(frozenset,R)))==n
    def accept(ban):
        return sum(1<<i for i,s in enumerate(R) if s.isdisjoint(ban))
    columns=[[accept(y|q) for q in [set()]+[{u} for u in U]] for y in [set()]+R]
    distinct=set(sum(columns,[]))
    def sums(w):
        return {m:sum(c for i,c in enumerate(w) if m>>i&1) for m in distinct}
    def support(w):
        assert min(w)>=0
        return sum(1<<i for i,x in enumerate(w) if x>0)
    def wins(S):
        # Winning days start at 1. Iterate until the set of legal first moves is stable.
        eligible=S
        horizon=1
        while True:
            if not all(m&eligible for m in columns[0]):return horizon-1
            ext=sum(1<<i for i in range(n) if (S>>i)&1 and all(m&eligible for m in columns[i+1]))
            if ext==eligible:return 'forever'
            assert not ext&~eligible
            eligible=ext
            horizon+=1
    def rank(p):
        pivots={}
        for m in sorted(distinct):
            row=[(m>>i)&1 for i in range(n)]
            for i in range(n):
                if not row[i]:continue
                if i not in pivots:
                    inv=pow(row[i],-1,p)
                    pivots[i]=[(j,(a*inv)%p) for j,a in enumerate(row) if a]
                    break
                a=row[i]
                for j,b in pivots[i]:row[j]=(row[j]-a*b)%p
        return len(pivots)
    # rank over Q bounded below by the modular rank, above by L-H in the kernel.
    rk=rank(1009)
    assert rk==n-1 and sums(L)==sums(H) and L!=H
    assert wins(support(L))==2 and wins(support(H))=='forever'
    assert [support(w).bit_count() for w in (L,H)]==[5*r+12,r*r+3*r+12]
    print('III r',r,'rows',n,'tests',(len(U)+1)*(n+1),'rank mod 1009',rk)
    print('exact endpoints',support(L).bit_count(),support(H).bit_count(),'win for',2,'days / forever')
    # Scale every coefficient by 1000. The input mass is (L+H)/2.
    base=[500*(a+b) for a,b in zip(L,H)]
    def move(w,src,dst):
        w=w.copy()
        w[list(rows).index(src)]-=1
        w[list(rows).index(dst)]+=1
        return w
    target=move(base,'F1_1','F1_2')
    assert min(target)>0 and sum(base)==sum(target)
    def at(t):
        return move([(1000-t)*a+t*b for a,b in zip(L,H)],'F1_1','F1_2')
    assert min(at(0))<0 and min(at(1001))<0
    for t,count in [(1,n-1),(500,n),(1000,r*r+3*r+12)]:
        u=at(t)
        assert support(u).bit_count()==count and wins(support(u))=='forever'
        assert sums(u)==sums(target)
    print('input shift 0.001, exact endpoint sizes',n-1,r*r+3*r+12)
    approx=move([1000*a for a in L],'Zg','F1_1')
    A,B=sums(base),sums(approx)
    assert sum(approx)==sum(base) and max(abs(A[m]-B[m]) for m in distinct)==1
    assert all(1000*abs(A[m]-B[m])<=A[m] for m in distinct)
    assert all((m&support(approx)) or not m for m in distinct)
    assert support(approx).bit_count()==5*r+13 and wins(support(approx))=='forever'
    print('unchanged input, relative tolerance 0.001: winning upper bound',support(approx).bit_count())

for r in [2,3,10]:
    audit(r)
