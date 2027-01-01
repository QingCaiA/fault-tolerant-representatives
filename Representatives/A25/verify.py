"""Exact second stage and small cases. Python 3.11, no third-party libraries."""
from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import combinations_with_replacement, product
from math import comb, lcm
from pathlib import Path
import argparse, json

if not __debug__:
    raise RuntimeError("Run without -O.")
ROOT = Path(__file__).resolve().parent
L = lcm(*range(1,16))
V = {0} | {i*L//j for i in range(1,16) for j in range(1,16)}
assert len(V)==144 and L==360360
def fmt(x):
    return str(Fraction(x,L))
def sums(a):
    out = [0]
    for u in a:
        out += [u+x for x in out]
    return tuple(out)

class Fold:
    def __init__(self,t):
        self.t=t
        self.w={x for x in V if x<=t}
        self.hi={t-x for x in self.w}
        self.u=self.w | self.hi
        self.c=self.w & self.hi
        self.mask={x:1<<j for j,x in enumerate(sorted(self.c))}
        # For an absolute step, count source points, not incidences.
        counts=Counter(d for x in self.c for d in {abs(x-y) for y in self.u})
        self.steps=lambda need: sorted(d for d,n in counts.items() if n>=need)
        self.first=lambda need: [d for d in self.steps(need) if d>0 and
                                    sum(x+d in self.u for x in self.c)>=need]

    def table(self,a,mirror=None,mode='holes',positive=False,anchor=False):
        """Return triples (score,mask,cost). A mirrored block has two faces.
        With the same core mask, the smallest cost dominates."""
        D=sums(a)
        Z={c-x for x in D for c in self.c}
        if mirror is not None:
            Z.update(mirror-c-x for x in D for c in self.c)
        if positive:
            Z={z for z in Z if 0<z and z+D[-1]<self.t}
        if anchor:
            Z={0}
        @cache
        def opt(seq):
            # Low-side winner recurrence, represented by lists, not bit indices.
            if len(seq)==1:
                return int(seq[0] in self.w)
            ans=0
            b=1
            while b<len(seq):
                left=tuple(v for j,v in enumerate(seq) if j&b==0)
                right=tuple(v for j,v in enumerate(seq) if j&b)
                ans=max(ans, len(self.w.intersection(left))+opt(right),
                             len(self.w.intersection(right))+opt(left))
                b*=2
            return ans
        def cost_face(seq):
            n=opt(seq)
            h=len((self.hi-self.c).intersection(seq))
            return len(seq)-n-h
        keep={}
        for z in Z:
            face=tuple(z+x for x in D)
            other=() if mirror is None else tuple(mirror-y for y in face)
            vals=face+other
            hits=set(vals)&self.c
            holes=sum(v not in self.u for v in vals)
            if not anchor and len(hits)<=holes:
                continue
            if mode=='holes':
                cost=holes
            elif mode=='distinct':
                cost=len(vals)-sum(v in self.w for v in vals)-len((self.hi-self.c).intersection(vals))
            else:
                assert mode=='winner'
                cost=cost_face(face)+(cost_face(other) if other else 0)
            assert cost>=holes
            mask=sum(self.mask[v] for v in hits)
            if anchor or len(hits)>cost:
                keep[mask]=min(keep.get(mask,cost),cost)
        opt.cache_clear()
        return sorted(((m.bit_count()-cost,m,cost) for m,cost in keep.items()),reverse=True)

def reach(need, table, slots, got=0, after=None):
    """At most 'slots' distinct positive marginal gains, optional second class."""
    if need<=0:
        return True
    tail=after[2] if after else 0
    # Filter again after removing the already covered hits. Re-sort by marginal gain.
    useful={}
    for g,m,cost in table:
        r=m & ~got
        if r.bit_count()>cost:
            useful[r]=min(useful.get(r,cost),cost)
    items=sorted(((r.bit_count()-c,r,c) for r,c in useful.items()),reverse=True)
    def dfs(i,used,k,n):
        if n<=0:
            return True
        if n<=tail and reach(n,after[0],after[1],used):
            return True
        if k==0:
            return False
        for j in range(i,len(items)):
            gain,m,cost=items[j]
            if k*gain+tail<n:
                break
            g=(m & ~used).bit_count()-cost
            if g>0 and dfs(j+1,used|m,k-1,n-g):
                return True
        return False
    return dfs(0,got,slots,need)

def small(tables):
    # Nonunit case: 4 levels of the other support. Counts are for signed sums.
    sizes=[sum(sorted((comb(k,j) for j in range(k+1)), reverse=True)[:4])*(1<<(7-k))
           for k in (5,6,7)]
    assert sizes==[120,112,112]
    heavy=[r for r in tables if len(r.c)>=49]
    assert [r.t for r in heavy]==[L,3*L//2,2*L,5*L//2,3*L]
    report=[]
    for r in heavy:
        if len(r.c)>=55:
            assert r.steps(55)==([0] if r.t==L else [0,L])
            if r.t==2*L:
                assert sum(c+L in r.c for c in r.c)==25
        steps=r.steps(19)
        d=lcm(*(Fraction(x,L).denominator for x in steps))
        assert 420%d==0
        k=sum(x*420%L==0 for x in r.c)
        assert k<49
        report.append(dict(T=fmt(r.t),core=len(r.c),steps19=list(map(fmt,steps)),
                           denominator=d,core420=k,steps55=list(map(fmt,r.steps(55)))))
    return dict(level_caps=sizes,heavy=report)

def five(tables):
    out=[]
    for r in tables:
        if len(r.c)<39:
            continue
        steps=r.steps(39)
        row=dict(T=fmt(r.t),free=list(map(fmt,steps)),first=list(map(fmt,r.first(39))),
                 first_in=0,first_out=0,paired=[])
        for a in combinations_with_replacement(steps,3):
            row['first_in']+=1
            assert not reach(39,r.table(a),10), (r.t,a)
        for d in r.first(39):
            R=r.t-d
            for a in combinations_with_replacement(steps,2):
                row['first_out']+=1
                singles=r.table(a,R,'distinct')
                if not reach(39,singles,10):
                    continue
                bound=max(i for i in range(33) if reach(i,singles,4))
                allowed=[]
                for step in r.steps(39-bound):
                    triples=r.table(a+(step,),R)
                    if reach(39,triples,3,after=(singles,4,bound)):
                        allowed.append(step)
                assert all(4*x%L==0 for x in [d,*a,*allowed])
                assert sum(4*c%L==0 for c in r.c)<39
                row['paired'].append(dict(d=fmt(d),a=list(map(fmt,a)),bound=bound,
                                          remaining=list(map(fmt,allowed))))
        out.append(row)
    return out

def three(tables,source):
    stages={}
    tails=[]
    for s in source.read_text('ascii').splitlines():
        tag,*line=s.split()
        t,m,*v=map(int,line)
        if tag=='stage':
            assert (t,m) not in stages and len(v)==5
            stages[t,m]=v
        else:
            assert tag=='tail' and len(v)==m
            tails.append((t,tuple(v)))
    assert len(set(tails))==len(tails)
    index={r.t:r for r in tables}
    assert set(stages)==set(product(index,[4,5]))
    assert len(tails)==sum(v[-1] for v in stages.values())
    counts=Counter((t,len(a)) for t,a in tails)
    for (t,m),(n,total,union,base,last) in stages.items():
        assert n==len(index[t].steps(23))
        assert total==comb(n+m-1,m) and total>=union>=base>=last==counts[t,m]
    report={'stage_totals':{},'multiple':[],'mirrors':0,'mirror_tail_checks':0}
    for m in (4,5):
        report['stage_totals'][str(m)]=[sum(v[j] for (t,k),v in stages.items() if k==m)
                                   for j in range(1,5)]
    for t,a in tails:
        r=index[t]
        assert sorted(a)==list(a) and set(a)<=set(r.steps(23))
        m=len(a)
        assert reach(23,r.table(a,mode='winner'),96>>m), (t,a)
        if m==4:
            # Applied after all rows involving the first coordinate were excluded.
            report['mirrors']+=1
            for d in r.first(23):
                report['mirror_tail_checks']+=1
                assert not reach(23,r.table(a,t-d,'winner'),3), (t,a,d)
        else:
            # Any second different nontrivial row cuts the size to at most 160.
            den=lcm(*(Fraction(x,L).denominator for x in a))
            mass=Counter((x*den)%L for x in r.c)
            upper=sum(v for _,v in mass.most_common(3))
            assert upper<39
            assert min(a)>0
            # With only one constraint, the 3 shifts are 0 and two interior ones.
            ((g,mask,_),)=r.table(a,mode='winner',anchor=True)
            other=r.table(a,mode='winner',positive=True)
            assert not reach(23-g,other,2,got=mask), (t,a)
            report['multiple'].append(dict(T=fmt(t),steps=list(map(fmt,a)),den=den,
                core3=upper,anchor_gain=g,other_max_gain=max([0]+[x for x,_,_ in other])))
    return report

def run(source):
    tables=[r for t in sorted(V) if t>0 and len((r:=Fold(t)).c)>=23]
    assert len(tables)==32
    print('small cases',flush=True)
    result=dict(small=small(tables))
    print('five-coordinate cases',flush=True)
    result['five']=five(tables)
    print('three-coordinate cases',flush=True)
    result['three']=three(tables,source)
    print('PASS',result['three']['stage_totals'],flush=True)
    return result

if __name__=="__main__":
    parser=argparse.ArgumentParser()
    parser.add_argument('--source',type=Path,default=ROOT/'evidence/screen.txt')
    parser.add_argument('--save',type=Path)
    args=parser.parse_args()
    res=run(args.source)
    if args.save:
        args.save.write_text(json.dumps(res,ensure_ascii=False,indent=2)+'\n',encoding='utf8')
    else:
        assert res==json.loads((ROOT/'evidence/checked.json').read_text('utf8'))


