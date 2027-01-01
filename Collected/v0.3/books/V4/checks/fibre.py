"""Finite tests of the two-row proof. No numerical linear algebra packages.
columns in {-1,0,1}², offsets b_j >= 1, period P >= 1, variable lengths b_j+P*x_j.
The polynomial has integer terms (coefficient, exponent vector in powers of 2**(P*x_j)).
"""
from itertools import product, combinations
from random import Random
import json


def det(a,b):
    return a[0]*b[1]-a[1]*b[0]


def image(cols,x):
    return tuple(sum(c[k]*z for c,z in zip(cols,x,strict=True)) for k in range(2))


def value(poly,P,x):
    return sum(c << (P*sum(a*z for a,z in zip(e,x,strict=True))) for c,e in poly)


def circuit(cols,I):
    for j in I:
        if cols[j]==(0,0):
            return {j:1}
    for i,j in combinations(I,2):
        if not det(cols[i],cols[j]):
            return {i:1,j:-1 if cols[i]==cols[j] else 1}
    if len(I)>=3:
        i,j,k=I[:3]
        a,b,c=cols[i],cols[j],cols[k]
        z={i:det(b,c),j:det(c,a),k:det(a,b)}
        return z if max(z.values())>0 else {i:-v for i,v in z.items()}


def shrink(cols,poly,P,point):
    """Construct the nearby nonzero solution from a supplied one."""
    A=max(max(e) for c,e in poly)
    x=list(point)
    before=image(cols,x)
    assert value(poly,P,x)!=0
    I=list(range(len(cols)))
    while (z:=circuit(cols,I)):
        steps,j=min((x[i]//v,i) for i,v in z.items() if v>0)
        for t in range(min(6*A,steps)+1):
            y=[u+(t-steps)*z.get(i,0) for i,u in enumerate(x)]
            if value(poly,P,y):
                break
        else:
            raise AssertionError('window')
        assert y[j]<=12*A+1 and min(y)>=0 and image(cols,y)==before
        I.remove(j)
        x=y
    return I,x


def unit(cols,rhs,P):
    if not cols:
        return () if rhs==(0,0) else None
    if len(cols)==1:
        u,=cols
        if u==(0,0) or det(u,rhs):
            return
        j=int(u[0]==0)
        nums=(rhs[j]*u[j],)
    else:
        u,v=cols
        d=det(u,v)
        if abs(d)!=1:
            return
        nums=(d*det(rhs,v),d*det(u,rhs))
    if all(z>=0 and z%P==0 for z in nums):
        return tuple(z//P for z in nums)


def eliminate(cols,b,P,p,h,poly):
    """Actual finite branch search. No assignment is supplied."""
    n=len(cols)
    A=max(max(e) for c,e in poly)
    S=12*A+1
    Q=6*(max(b)+S*P)
    assert 1<=n<=6 and all(0<=v<=p for v in h)
    assert all(h[i]==p or all(c[i]>=0 for c in cols) for i in range(2))
    for r in range(3):
        for J in combinations(range(n),r):
            basis=[cols[j] for j in J]
            if unit(basis,(0,0),P) is None:
                continue
            K=[j for j in range(n) if j not in J]
            # At most one additional exceptional small coordinate.
            for extra in [None]+(K if r==1 else []):
                for vals in product(*(range(S+1) if i!=extra else range(S+1,Q//P+1) for i in K)):
                    x=[0]*n
                    for i,v in zip(K,vals):
                        x[i]=v
                    const=image(cols,[y+P*z for y,z in zip(b,x)])
                    rest=unit(basis,(h[0]-const[0],h[1]-const[1]),P)
                    if rest is None:
                        continue
                    for i,v in zip(J,rest):
                        x[i]=v
                    if value(poly,P,x):
                        m=[y+P*z for y,z in zip(b,x)]
                        assert image(cols,m)==h and p+sum(m)<=5*p+10*Q
                        return x


def geometry(p,q,r,m,n):
    marks=[m-q,n-r]
    cuts=sorted({p,q,r,m,n,*[v for v in marks if v>p]})
    cols=[tuple(int(l<t<=a)-int(t<=z) for l,a,z in zip((q,r),(m,n),marks))
          for t in cuts[1:]]
    lens=[j-i for i,j in zip(cuts,cuts[1:])]
    h=tuple(min(p,v) for v in marks)
    assert image(cols,lens)==h
    return cols,lens,h


def tests():
    rng=Random(1201)
    dirs=list(product((-1,0,1),repeat=2))
    circuits=shrank=0
    for cols in product(dirs,repeat=3):
        z=circuit(cols,[0,1,2])
        assert image(cols,[z.get(i,0) for i in range(3)])==(0,0)
        assert max(map(abs,z.values()))<=2 and max(z.values())>=1
        circuits+=1
        P=rng.randint(1,4)
        x=[rng.randint(100,250) for _ in range(3)]
        poly=[(1,(1,0,2)),(-1,(0,2,0)),(1,(0,0,0))]
        I,y=shrink(cols,poly,P,x)
        assert len(I)<=2 and all(y[j]<=25 for j in range(3) if j not in I)
        shrank+=1
    # On the infinite fibre x0=x1=x2, cancellation hides the boundary x=0,1.
    inf=eliminate([(-1,0),(1,-1),(0,1)],[1]*3,1,0,(0,0),
                  [(1,(0,0,2)),(-3,(0,0,1)),(2,(0,0,0))])
    assert inf==[2]*3
    cases=twos=0
    for n in range(3,22):
        for m in range(2,n):
            for p in [0,*range(2,m)]:
                for q,r in product(range(max(1,p),m),repeat=2):
                    cols,x,h=geometry(p,q,r,m,n)
                    cases+=1
                    for i,j in combinations(range(len(cols)),2):
                        if abs(det(cols[i],cols[j]))!=2:
                            continue
                        twos+=1
                        residual=sum(x)-x[i]-x[j]
                        assert min(x[i],x[j])<=residual
    checks=0
    for u,v in product(dirs,repeat=2):
        if abs(det(u,v))!=2:
            continue
        for X,Y in product(range(20),repeat=2):
            lo=[u[i]*X+v[i]*Y for i in range(2)]
            for p in (0,2,9,20,70):
                Q=max(abs(a-p) if min(u[i],v[i])<0 else max(0,-a,a-p)
                      for i,a in enumerate(lo))
                assert min(X,Y)<=Q
                checks+=1
    # The direct comparison below is complete because all columns
    # are nonnegative and each column has a nonzero entry.
    yes=no=0
    for cols in [[(1,0),(1,1),(0,1)],[(1,0),(0,1),(1,0)],[(1,1)]*3]:
        for P in (1,3):
            b=[1,2,1]
            for poly in [[(1,(1,0,0)),(-1,(0,0,1))],[(1,(0,0,0)),(-1,(0,0,0))]]:
                hits={image(cols,[c+P*t for c,t in zip(b,x)])
                      for x in product(range(9),repeat=3) if value(poly,P,x)}
                for h in product(range(9),repeat=2):
                    sol=eliminate(cols,b,P,max(h),h,poly)
                    assert (sol is not None)==(h in hits)
                    yes+=int(sol is not None)
                    no+=int(sol is None)
    return dict(circuits=circuits, shrunk=shrank, infinite=inf,
                geometries=cases, minors_two=twos, sign_tests=checks, yes=yes,no=no,
                example=geometry(2,3,4,6,8))


if __name__=='__main__':
    print(json.dumps(tests(),indent=2))

