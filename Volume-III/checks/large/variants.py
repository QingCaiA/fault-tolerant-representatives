"""Independent occupancy counts, pool probabilities, and two joint-table oracles.
Run with Python 3.11+, no external package. Import Table and call .lookup(row)."""
from itertools import product
from math import comb, factorial, prod
from fractions import Fraction as Q
from pathlib import Path
import json, sys
from verify import boards, GROUPS, support

def audit(a,s):
    # Recompute the probability of a disjoint P directly by hypergeometric
    # probabilities in all the three-element pools.
    def group(r,m):
        for u,z,d in product(range(2),repeat=3):
            e=3-u-z-d
            occ=3**r*(r if d else 1)*m**z*comb(3,e)
            inj=occ*(1+d)*factorial(e)
            ratio=sum(prod(Q(comb(3-(1+d*(j==0)),1+(i==j)),comb(3,1+(i==j)))
                     for j in range(r)) for i in range(r))/r
            ratio*=Q(m-z,m)/(Q(2,3)**r/2)
            pools=[1,z,1-z,Q(d,r),1-d,u,1-u]
            for use in (Q(r+d,3*r),Q(z,m),Q(e,3)):
                pools.extend([use,1-use])
            yield u,occ,inj,ratio*Q(3-e,3),ratio,pools
    types=[]
    for row in product(*(group(r,m) for r,m in GROUPS)):
        nq=sum(t[0] for t in row)
        if nq>1:continue
        y=[prod(t[3] for t in row)]
        y.extend(0 if nq else prod(t[4 if i==j else 3] for j,t in enumerate(row)) for i in range(3))
        rates=sum((t[5] for t in row),[])+[nq,1-nq]
        types.append((prod(t[1] for t in row),prod(t[2] for t in row),y,rates))
    M=sum(x[1] for x in types)
    c=[min(y[i] for _,_,y,_ in types if y[i] and (not i or not y[0])) for i in range(4)]
    K=sum(Q(m,M)*sum(w/h for w,h in zip(y,c)) for _,m,y,_ in types)
    e=min(sum(Q(m,M)*rates[j] for _,m,_,rates in types) for j in range(len(types[0][3])))
    assert (M,K,e)==(552278754843192,Q(2361800,534573),Q(13255,118794))
    tails=[comb(2*a+1,a+j)*comb(2*s,s-j) for j in range(s+1)]
    w=[n*factorial(a+j)*factorial(s)//factorial(j) for j,n in enumerate(tails)]
    p=Q(sum(w[:2]),sum(w))
    assert p*K<Q(11,100)<e
    assert all(Q(11,100)<v<Q(89,100) for v in (Q(s,a+1+2*s),(a+Q(s*(a+1),a+1+2*s))/(2*a+1)))
    assert Q(s*(a+1),a+1+2*s)>2
    n=69+2*(a+s)
    base=sum(v[0] for v in types)
    b=3
    loss=27*3**16*(4*b*b+4*7*b)
    return dict(boards=25+a+s,names=n,occupancies=base*sum(tails),
                injections=M*sum(w),p=p,K=K,pK=p*K,minimum_pool=e,
                tail_slices=sum(tails[:2]),all_deleted_table_rows=base*sum(tails)-loss*sum(tails[:2]),
                direct_joint_rows=base*sum(tails)-loss*sum(tails[:2])+1008,
                gap_interval=[1008+9-n,1008+n-9])

class Table:
    """A fixed compressed joint table. Lists and rows use zero-based physical names."""
    def __init__(self,size=47,joint=True):
        self.a,self.s={47:(14,8),52:(17,10)}[size]
        a,s=self.a,self.s
        self.joint=joint
        self.q,self.core,self.H,self.F,self.lists,self.n=boards(GROUPS,a,s)
        self.layer=[comb(a+1,j)*comb(2*s,s-j) for j in range(s+1)]
        w=self.layer
        self.f={0:Q(-1),1:Q(-1),2:Q(6*w[0]+5*w[1],4*w[2]),6:-Q(2*w[0]+w[1],4*w[6])}
        for k in (0,1):
            assert sum(w[j]*c*j**k for j,c in self.f.items())==0
        assert all(-1<c<Q(1,3) for j,c in self.f.items() if j>1)
        self.delta=[]
        self.first=[]
        for h in range(3):
            x=[]
            for pools,C,E,_ in self.core:
                x.extend(v[h] for v in pools)
                x.extend([C[h]]+[z for i,z in enumerate(E) if i!=h])
            tail=(self.H[-a:]+self.F[-s:] if h==1 else self.H[:a]+self.F[:s])
            self.first.append(tuple(x+tail))
            v=frozenset(tail)
            add=[y for y in self.H if y not in v]
            rem=[y for y in self.F if y in v]
            def swap(i,j):return (v-set(rem[i:j]))|set(add[i:j])
            # A signed rectangle on the terminal occupancies.
            corr={v:1,swap(0,2):-1,swap(2,4):-1,swap(0,4):1}
            assert sum(corr.values())==0 and len(corr)==4
            for y in self.H+self.F:assert sum(c for t,c in corr.items() if y in t)==0
            delta={t:c*Q(8,3)*Q(self.tw(0),self.tw(len(t.intersection(self.H))-a)) for t,c in corr.items()}
            for t,c in delta.items():
                j=len(t.intersection(self.H))-a
                assert (j==0 and self.f[0]+c==Q(5,3)) or (j>0 and -1<self.f.get(j,0)+c<Q(1,3))
            self.delta.append(delta)
    def tw(self,j):
        return factorial(self.a+j)*factorial(self.s)//factorial(j)
    def legal(self,row):
        return len(row)==len(set(row))==len(self.lists) and all(z in v for z,v in zip(row,self.lists))
    def lookup(self,row):
        """Return (canonical original row, occupancy multiplicity, weight of THIS input row).
        The noncanonical rows have stored weight zero, even if their occupancy survives."""
        if not self.legal(row):raise ValueError('not an original injection')
        X=set(row)
        t=frozenset(X.intersection(self.H+self.F))
        j=len(t.intersection(self.H))-self.a
        w=self.tw(j)
        canonical=[]
        varies=True
        hset={0,1,2}
        coeff=Q(1)
        dcount=0
        for i,(pools,C,E,sub) in enumerate(self.core):
            doubled=[]
            for pool in pools:
                used=sorted(X.intersection(pool))
                canonical.append(used[0])
                hset.intersection_update(pool.index(y) for y in used)
                doubled+=used[1:]
            z=sorted(X.intersection(C))
            es=sorted(X.intersection(E))
            u=3-len(z)-len(doubled)-len(es)
            assert u in (0,1)
            w*=factorial(len(es))*(1+len(doubled))
            if len(es)!=2 or u:varies=False
            hset.intersection_update(jj for jj,y in enumerate(E) if y not in X)
            if doubled:
                coeff*=-Q(3) if i==0 else -Q(1,3)
                dcount+=1
            canonical.extend(z if z else [es.pop(0)])
            canonical.extend(doubled if doubled else [es.pop(0)])
            canonical.append(self.q if u else es.pop(0))
            assert not es
        canonical=tuple(canonical+sorted(t))
        assert self.legal(canonical) and set(canonical)==X
        weight=Q(w)
        if varies:
            avg=self.f.get(j,Q(0))
            if self.joint:
                avg+=sum(self.delta[h].get(t,Q(0)) for h in hset)/Q(2**dcount)
            weight*=1+coeff*avg
        assert weight>=0
        return canonical,w,weight if tuple(row)==canonical else Q(0)
    def move(self,ban=-1,yesterday=None):
        """First or second move of the direct joint table. -1 means empty."""
        if not self.joint:raise ValueError('no causal guarantee for this table')
        if yesterday is None:
            row=next(x for x in self.first if ban not in x)
        else:
            avoid=set(yesterday)|{ban}
            def free(seq):return [y for y in seq if y not in avoid]
            row=[]
            for pools,C,E,_ in self.core:
                avail=[free(pool) for pool in pools]
                row.extend(v[0] for v in avail)
                row.extend([free(C)[0],next(v[1] for v in avail if len(v)==2),free(E+[self.q])[0]])
            h=free(self.H)
            row=tuple(row+h[:self.a]+(h[self.a:]+free(self.F))[:self.s])
            assert not set(row)&avoid
        assert self.legal(row) and ban not in row
        return row

def test(size,save=False):
    table,bad=Table(size),Table(size,False)
    report=audit(table.a,table.s)
    if save:Path(__file__).with_name('lists%d.json'%size).write_text(json.dumps(table.lists,indent=1)+'\n',encoding='utf8')
    for x in table.first:
        assert table.lookup(x)[2]>0 and bad.lookup(x)[2]==0
        y=list(x)
        y[-1],y[-2]=y[-2],y[-1]
        assert table.lookup(y)[0]==x and table.lookup(y)[2]==0
    answers=set()
    for b1 in range(-1,table.n):
        x=table.move(b1)
        for b2 in range(-1,table.n):answers.add(table.move(b2,x))
    assert all(table.lookup(y)[2]>0 for y in answers)
    report.update(paths=(table.n+1)**2,distinct_answers=len(answers),f=table.f,
                  opening_corrections=[list(d.values()) for d in table.delta],first=table.first)
    return report

if __name__=='__main__':
    if not __debug__:raise RuntimeError('run without -O')
    print(json.dumps([test(size,'--save-lists' in sys.argv) for size in [47,52]],default=str,indent=2))
