"""十二条孤立行的排除。Python 3.10+，标准库，纯整数、分数运算。"""
if not __debug__: raise RuntimeError('请保持断言')
from itertools import product,combinations_with_replacement,permutations
from collections import Counter
from math import comb,floor,ceil
from functools import lru_cache
scale=10**10
def trees():
    lt=[i for i in range(1,32)]
    by=[[]]+[[i for i in lt if i.bit_count()==k] for k in range(1,6)]
    pc=[tuple([0]+[sum(1<<u for u,i in enumerate(p) if j>>i&1) for j in lt]) for p in (x+(4,) for x in permutations(range(4)))]
    # generation in (degree, mask) order
    def groups(k,r=6,last=1):
        if not r:
            if not k:yield ()
            return
        for v in range(last,6):
            if (v-1)*r>k:break
            for more in groups(k-v+1,r-1,v):
                yield (v,)+more
    def arrays(g):
        return product(*(combinations_with_replacement(by[v],g.count(v)) for v in sorted(set(g))))
    for diff in range(5):
        for g in groups(diff):
            for x in arrays(g):
                o=tuple(y for z in x for y in z)
                # pin one of the first 4 up to permutation
                for ca in range(1,6-diff+1):
                    eb=6-diff-ca
                    if eb==0 or ca>5 or eb>5:continue
                    for c in by[ca]:
                        if (c&15)!=(1<<(c&15).bit_count())-1:continue
                        eligible=[p for p in pc if p[c]==c]
                        for e in by[eb]:
                            if any(p[e]<e for p in eligible):continue
                            h=(c,*o,e)
                            if any(sum(t>>i&1 for t in h)<2 for i in range(5)):continue
                            # compare in numeric order
                            if any(p[e]==e and tuple(sorted(p[t] for t in o))<tuple(sorted(o)) for p in eligible):continue
                            edges=[(i,5+j) for j,m in enumerate(h) for i in range(5) if m>>i&1]
                            masks=[1<<j for j in range(13)]
                            outs=[]
                            while edges:
                                for a,b in edges:
                                    if sum(x==a for x,y in edges)==1:i,j,sign=a,b,1
                                    elif sum(y==b for x,y in edges)==1:i,j,sign=b,a,-1
                                    else:continue
                                    outs.append((a,b,masks[i],sign))
                                    masks[j]|=masks[i]
                                    edges.remove((a,b))
                                    break
                                else:break
                            if not edges:yield h,outs

from collections import defaultdict
from math import prod
from fractions import Fraction as Q
param=((2,4),(7,3),(7,3))
p=Q(comb(29,14)+15*comb(29,13),comb(44,14))
def local(r,m):
    for u,h,z in product(range(2),range(r+1),range(2)):
        if h==z==0:continue
        mass=Q((1 if not h else (3 if h==1 and u else 2))*m**z,3**u)
        yield u,h,z,mass
box=defaultdict(lambda:[Q(),Q(),Q()])
acc=defaultdict(lambda:defaultdict(Q))
for row in product(*(local(*t) for t in param)):
    n=sum(g[0] for g in row)
    if n>1: continue
    mass=prod(t[3] for t in row)/Q(529997,3)
    g,h,i=row
    it=([('T',1),('A',Q(g[2],4)),('B',1-g[2]), ('C',int(h[1]==1)),('D',int(h[1]==2)),('E',int(not h[1])),
         ('q1',g[0]),('q2',h[0]),('e1',int(not g[1])),('d1',int(g[1]==1)),('d2',int(g[1]==2)),
         ('C2',Q(h[2],3)),('none',1-h[2])])
    ordinary=[j for j,y in enumerate(row) if not y[0]]
    which=[j for j in ordinary if not (row[j][2] and row[j][1])]
    for name,value in it:
        b=box[name]
        b[0]+=value*mass
        if n==0:
            fac=1
            if len(which)==3:
                fac-=prod(1 if not row[j][1] else -Q(m-1,r-1) for j,(r,m) in enumerate(param))
            b[1]+=value*mass*fac
            b[2]+=value*mass*fac
        elif not which:
            b[1]+=value*mass;b[2]+=value*mass
        else:
            if len(which)==1:
                j,=which
                r,m=param[j];al=Q(m-1,r-1)
                acc[name][j]+=mass*value*(1 if not row[j][1] else -al)
                b[1]+=value*mass
                b[2]+=value*mass
            else:
                sel={'A':0,'B':0,'C':1,'D':1,'E':1,'e1':0,'d1':0,'d2':0,'C2':1,'none':1}.get(name)
                up=low=mass
                for j in which:
                    r,m=param[j]
                    al=Q(m-1,r-1)
                    tau=2*r*al/m
                    if j==sel:
                        up*=1+(al if row[j][1] else 1/al)
                        low=0
                    else:
                        up*=1 if row[j][1] else tau
                        low*=1/tau if row[j][1] else 1
                b[2]+=value*up
                b[1]+=value*low
# NB sum min terms after aggregating by j valid only when the sign/ratio fixed! event either fixed per b,p or reading uniform group, no sum cancellations across subblocks for events.
for name in box:
    orig,lo,hi=box[name]
    for j,v in acc[name].items():
        r,m=param[j];al=Q(m-1,r-1)
        lo+=min(-v,v/al)
        hi+=max(-v,v/al)
    box[name]=[floor((orig-p*hi)*scale)-1, ceil((orig-p*lo)*scale)+1]
    print(name,*box[name])


assert 3*Q(30,comb(29,14)**2) < Q(1,scale)
assert Q(15*45961612655,3627425199596)/p/(comb(29,14)*comb(44,14)) < Q(30,comb(29,14)**2)
expected = {
    'A':(2059908168,2063169693), 'B':(1644783792,1667462610),
    'C':(1432122426,1436569421), 'D':(1326650185,1330529459),
    'E':(491577305,500149232), 'q1':(1885517202,1889503403),
    'q2':(1661187797,1670129415), 'e1':(1594450958,1602331295),
    'd1':(4307527340,4321793266), 'd2':(3982438167,3996016817),
    'C2':(2512665363,2519829974), 'none':(2345604755,2360405478)
}
assert all(tuple(box[k])==v for k,v in expected.items())
extra=('q1','q2','e1','d1','d2','C2','none')
def exclude(tree,edges):
    assert len(edges)==12
    data=[box[s] for s in 'AAAABC'+'D'*6+'E']
    assert min(box[z][0] for z in 'AB')>max(box[z][1] for z in 'CDE')
    def limits(v):
        # Coefficients of signed node masses. Subtract any common constant.
        upper,lower=100*scale,-100*scale
        for t in (min(v),max(v),sorted(v)[6],0):
            f=[(x-t)*(1 if j<5 else -1) for j,x in enumerate(v)]
            lower=max(lower,sum(x*data[j][int(x<0)] for j,x in enumerate(f)))
            upper=min(upper,sum(x*data[j][int(x>0)] for j,x in enumerate(f)))
        return lower,upper
    coeff=[[s*(mask>>j&1) for j in range(13)] for _,_,mask,s in edges]
    spans=[limits(v) for v in coeff]
    if any(hi<=0 for lo,hi in spans):return 'edge'
    picks=defaultdict(list)
    vec={}
    def subsets(i,lo,hi,k):
        if lo>max(box[t][1] for t in extra):return
        if i<12:
            subsets(i+1,lo,hi,k)
            l,u=spans[i]
            subsets(i+1,lo+max(l,0),hi+u,k|(1<<i))
            return
        tags=[t for t in extra if lo<=box[t][1] and hi>=box[t][0]]
        if not tags:return
        v=[sum(coeff[b][j] for b in range(12) if k>>b&1) for j in range(13)]
        lower,upper=limits(v)
        for t in tags:
            if lower>box[t][1] or upper<box[t][0]:continue
            # If cross-pool disk uses e, the C/e disk must use C.
            if t=='e1' and any(a==4 and k>>b&1 for b,(a,*_) in enumerate(edges)):continue
            if t=='none' and any(r==12 and k>>b&1 for b,(_,r,*_) in enumerate(edges)):continue
            picks[t].append(k)
            vec[k]=v
    subsets(0,0,0,0)
    for tag in extra:
        if not picks[tag]:return "missing_"+tag

    @lru_cache(None)
    def compatible(x,y):
        a,b=box[x[0]]
        c,d=box[y[0]]
        for sign,u,v in [(1,a+c,b+d),(-1,a-d,b-c)]:
            lo,hi=limits([j+sign*k for j,k in zip(vec[x[1]],vec[y[1]])])
            if lo>v or hi<u:return False
        return True
    def choose(tags,prev=(),k=0,start=0):
        if not tags:
            yield prev
            return
        t,*rest=tags
        for item in picks[t]:
            if item<start or item&k:continue
            if not all(compatible((t,item),r) for r in prev):continue
            border=item+1 if rest and t==rest[0] else 0
            yield from choose(rest,prev+((t,item),),k|item,border)
    groups=[]
    for tags in [('q1','q2','q2'),('none','C2','C2','C2'),('e1','d1','d2')]:
        g=list(choose(tags))
        if not g:return 'partition_'+tags[0]
        groups.append(g)
    def search(i,prev=()):
        if i==len(groups):return True
        return any(search(i+1,prev+z) for z in groups[i]
                   if all(compatible(a,b) for a in z for b in prev))
    if search(0):
        raise AssertionError(('surviving tree',tree))
    return 'joint'

if __name__=='__main__':
    # No proper component can have equal mass on the two sides.
    cuts=0
    for digits in product(range(5),range(2),range(2),range(7),range(2)):
        if sum(digits) in (0,13): continue
        cuts+=1
        left=[sum(n*box[t][k] for n,t in zip(digits[:2],'AB')) for k in (0,1)]
        right=[sum(n*box[t][k] for n,t in zip(digits[2:],'CDE')) for k in (0,1)]
        assert left[1]<right[0] or right[1]<left[0],digits
    assert cuts==278
    print('No balanced cut in',cuts,'classes')
    count=Counter(exclude(h,es) for h,es in trees())
    print('Denominator',scale,'trees',sum(count.values()),count)
    assert count == Counter(edge=6532, missing_none=87, missing_e1=14, missing_q1=10,
                            partition_q1=240, partition_none=18, joint=18)
    print('PASS: no 12-edge tree')
