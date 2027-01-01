"""Binary menus. Standard library, Python 3.11+. Integer bit masks, exact rational fees."""
from collections import defaultdict
from fractions import Fraction
from functools import reduce
from itertools import combinations, groupby
import json
from operator import xor
import sys

def total(vs):
    return reduce(xor,vs,0)

def reduce_word(x,piv):
    for j in sorted(piv,reverse=True):
        if x >> j & 1:
            x ^= piv[j]
    return x

def basis(ids,v):
    piv={}
    keep=set()
    for i in ids:
        y=reduce_word(v[i],piv)
        if y:
            piv[y.bit_length()-1]=y
            keep.add(i)
    return piv,keep

def dp(ids,v,c):
    out={0:(Fraction(0),())}
    for i in ids:
        update(out,i,v,c)
    return out

def update(out,i,v,c):
    for t,(p,a) in list(out.items()):
        y=t^v[i]
        q=p+c[i]
        if y not in out or q<out[y][0]:
            out[y]=q,a+(i,)

def live(tag,z):
    return z is None or tag!=z

def parse_fee(x):
    if type(x) not in (int,str,Fraction):
        raise ValueError("exact fee required")
    f=Fraction(x)
    if f<0: raise ValueError("negative fee")
    return f

def check_word(x):
    if type(x)!=int or x<0: raise ValueError("expected a nonnegative integer bit word")
    return x

def min_hits(cuts,upper):
    """Exact finite hitting problem, including a closed form when <=2 suffice."""
    if not cuts: return set()
    assert all(c & upper for c in cuts)
    common=set.intersection(*(set(c) for c in cuts))
    if common: return {min(common)}
    if len(upper)==2: return set(upper)
    best=set(upper)
    def rec(hit,rest):
        nonlocal best
        if not rest:
            if len(hit)<len(best): best=set(hit)
            return
        if len(hit)+1>=len(best): return
        for i in sorted(min(rest,key=lambda e:(len(e),sorted(e)))):
            rec(hit|{i},[c for c in rest if i not in c])
    rec(set(),list(cuts))
    return best

class Plan:
    """Rows are [absolute value, optional physical name, fee]. First row is the fixed anchor."""
    def __init__(self,groups):
        self.groups=[]
        for rows in groups:
            if len(rows) not in (1,2): raise ValueError("one anchor and at most one alternative")
            g=[]
            for x,name,c in rows:
                if name is not None and type(name)!=str: raise ValueError("invalid name")
                g.append((check_word(x),name,parse_fee(c)))
            if g[0][1:]!=(None,0): raise ValueError("invalid anchor")
            self.groups.append(g)
        self.offset=total(g[0][0] for g in self.groups)
        self.I=[i for i,g in enumerate(self.groups) if len(g)==2]
        self.v={i:self.groups[i][0][0]^self.groups[i][1][0] for i in self.I}
        self.c={i:self.groups[i][1][2] for i in self.I}
        self.tag={i:self.groups[i][1][1] for i in self.I}
        self.Z=[None]+sorted({s for s in self.tag.values() if s is not None})
        self.d=len(basis(self.I,self.v)[0])
        self.free=[i for i in self.I if not self.c[i]]
        self.paid=[i for i in self.I if self.c[i]]
        self.U,S=basis(self.free,self.v)
        self.r=len(S)
        self.B=set(S)
        self.delta={}
        self.refined={}
        for z in sorted({self.tag[i] for i in S if self.tag[i] is not None}):
            initial=sorted(self.survive(S,z))
            piv,T=basis(initial+self.survive(self.free,z),self.v)
            self.B.update(T)
            if len(piv)<self.r:
                self.delta[z]=self.r-len(piv)
                self.refined[z]=piv
        h=1<<(self.d-self.r)
        self.bound=2*self.r-sum(self.delta.values())+2*(h-1)+h*sum((1<<x)-1 for x in self.delta.values())
        self.key={i:reduce_word(self.v[i],self.U) for i in self.paid}
        by_key=defaultdict(list)
        for i in sorted(self.paid,key=lambda j:(self.c[j],j)):
            if self.key[i]: by_key[self.key[i]].append(i)
        for row in by_key.values():
            j=row[0]
            self.B.add(j)
            if self.tag[j] is not None:
                alt=next((k for k in row if self.tag[k]!=self.tag[j]),None)
                if alt is not None: self.B.add(alt)
        for z,piv in self.refined.items():
            seen={0}
            for i in sorted(self.survive(self.paid,z),key=lambda j:(self.c[j],j)):
                x=reduce_word(self.v[i],piv)
                if x not in seen:
                    self.B.add(i)
                    seen.add(x)
        assert len(self.B)<=self.bound<=2*((1<<self.d)-1)

    def survive(self,ids,z):
        return [i for i in ids if live(self.tag[i],z)]

    def requirements(self):
        """Positive price layers on the quotient, one DP pass per scenario."""
        cuts=defaultdict(set)
        for z in self.Z:
            piv=self.refined.get(z,self.U)
            vals={i:reduce_word(self.v[i],piv) for i in self.survive(self.paid,z)}
            prev=dp([],vals,self.c)
            for price,it in groupby(sorted(vals,key=self.c.get),self.c.get):
                row=list(it)
                bins=defaultdict(list)
                for i in row: bins[vals[i]].append(i)
                for y,ids in bins.items():
                    if y not in prev or prev[y][0]>price:
                        assert len({self.key[i] for i in ids})==1
                        cuts[self.key[ids[0]]].add(frozenset(ids))
                for i in row: update(prev,i,vals,self.c)
        return dict(cuts)

    def enough_free(self,B):
        return all(len(basis(self.survive(B,z),self.v)[0])==self.r-self.delta.get(z,0) for z in self.Z)

    def exact(self):
        """Exponential in general. The initial bound is a feasible incumbent."""
        F=set(self.free)&self.B
        for k in range(self.r,len(F)):
            sol=next((set(X) for X in combinations(self.free,k) if self.enough_free(X)),None)
            if sol is not None:
                F=sol
                break
        for x,cuts in self.requirements().items():
            F.update(min_hits(cuts,{i for i in self.B if self.key.get(i)==x}))
        return F

    def summary(self):
        return dict(d=self.d,r=self.r,drop=self.delta,bound=self.bound,B=sorted(self.B),offset=self.offset)

    def table(self,z,B=None):
        return dp(self.survive(sorted(self.B if B is None else B),z),self.v,self.c)

    def answer(self,z,target,B=None,table=None):
        if z is not None and type(z)!=str: raise ValueError("invalid name")
        t=check_word(target)^self.offset
        tbl=table if table is not None else self.table(z,B)
        if t not in tbl:
            piv,_=basis(self.survive(self.I,z),self.v)
            u=reduce_word(t,piv)
            assert u
            bit=u.bit_length()-1
            width=max([t.bit_length()]+[v.bit_length() for v in self.v.values()])
            mask=sum(1<<j for j in range(width) if reduce_word(1<<j,piv)>>bit&1)
            return dict(ok=False,mask=mask)
        cost,x=tbl[t]
        chosen=set(x)
        return dict(ok=True,price=str(cost),rows=[int(i in chosen) for i in range(len(self.groups))])

    def verify(self,z,target,ans,B,potential):
        """Independent optimality inequality on every live generator, including discarded ones."""
        t=target^self.offset
        Q=self.survive(self.I,z)
        if not ans['ok']:
            mask=ans['mask']
            assert (t&mask).bit_count()%2==1 and all((self.v[i]&mask).bit_count()%2==0 for i in Q)
            return
        ids=ans['rows']
        assert len(ids)==len(self.groups)
        assert all(0<=j<len(g) and (j==0 or i in B) and live(g[j][1],z)
                   for i,(g,j) in enumerate(zip(self.groups,ids)))
        rows=[g[j] for g,j in zip(self.groups,ids)]
        assert total(r[0] for r in rows)==target
        assert sum((r[2] for r in rows),Fraction())==potential[t]==Fraction(ans['price'])
        assert potential[0]==0
        assert all(x^self.v[i] in potential and potential[x^self.v[i]]<=p+self.c[i]
                   for x,p in potential.items() for i in Q)

def solve(obj):
    p=Plan(obj['groups'])
    B=p.exact() if obj.get('exact',False) else p.B
    answers=[]
    for z,t in obj['queries']:
        table=p.table(z,B)
        a=p.answer(z,t,B,table)
        potentials={x:e[0] for x,e in table.items()}
        p.verify(z,t,a,B,potentials)
        if a['ok']: a['potential']={str(x):str(y) for x,y in potentials.items()}
        answers.append(a)
    return dict(plan=p.summary(),selected=sorted(B),answers=answers)

if __name__=='__main__':
    if not __debug__: raise SystemExit('assertions required')
    demo=dict(groups=[[[4,None,0],[5,'red',0]],[[0,None,0],[2,'red',1]],
                      [[0,None,0],[3,'blue','3/2']],[[0,None,0],[2,None,3]]],
              exact=True,queries=[[None,7],['red',7],['blue',7],['red',12]])
    if len(sys.argv)>1:
        with open(sys.argv[1],encoding='utf8') as f: demo=json.load(f)
    print(json.dumps(solve(demo),indent=2,ensure_ascii=False))
