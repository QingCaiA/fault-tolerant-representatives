"""Exact state counts and explicit restartable readers on the raw word model.
A word code is (a,h), inclusive endpoints along one multiplicative chain.
(0,0) denotes the all-zero word. Bit positions count from the right, starting at 1.
"""
from collections import defaultdict
from direct import Shape

ZERO=(0,0)


def need(ok, why):
    if not ok:
        raise AssertionError(why)


def counts(n):
    h=n.bit_length()-1
    a=[0]+[(n>>(j-1))-(n>>j) for j in range(1,h+1)]+[0]
    return {j:a[j]-a[j+1] for j in range(1,h+1)}


def words(n):
    return 2*n-n.bit_count()-(n.bit_length()-1)


def optimal(n,t):
    if n<1 or t<0:
        raise ValueError((n,t))
    H=words(n)
    if t<=1:
        return (H+t)//(1+t)
    if t==2:
        return max((n+2)//3,(H+3)//4)
    if t>=n-1:
        return 1
    h=n.bit_length()-1
    if t >= 1+max(0,h-1).bit_length():
        return (n+t)//(t+1)
    slots=1+sum(c*max(l,(l*(l+1)+(1<<t)-1)>>t) for l,c in counts(n).items())
    return (slots+t)//(t+1)


def quick(n,t):
    h=n.bit_length()-1
    return n==1 or t>=max(3,1+(h-1).bit_length())


def first_slot(n,t,word):
    """State number when the sorted start-coordinate construction applies."""
    a,_=word
    return optimal(n,t)-1 if a==0 else (a-2)%optimal(n,t)


def quick_decode(n,t,state,bit):
    D=optimal(n,t)
    if not quick(n,t) or not 0<=state<D:
        raise ValueError("outside quick regime")
    a=2+state
    for _ in range(t):
        if a>n:
            return ZERO
        if bit(a):
            lo,hi=0,(n//a).bit_length()
            while hi-lo>1:
                mid=(lo+hi)//2
                if bit(a<<mid):
                    lo=mid
                else:
                    hi=mid
            return a,a<<lo
        a+=D
    return (a,a) if a<=n else ZERO


def chains(n):
    for i in range(2,n+1):
        if i%2 or i==2:
            yield [i<<k for k in range((n//i).bit_length())]


def codes(n):
    yield ZERO
    for line in chains(n):
        for i,a in enumerate(line):
            for b in line[i:]:
                yield a,b


def is_one(code,pos):
    a,b=code
    return int(bool(a and a<=pos<=b and pos%a==0 and (pos//a).bit_count()==1))


def tour(line,sizes,cap):
    """Orient each pair toward its assigned endpoint by filling the win counts."""
    v=len(line)
    req={i:k-1 for i,k in enumerate(sizes)}
    bags=[[(x,x)] for x in line]
    while req:
        x=min(req,key=req.get)
        d=req.pop(x)
        need(0<=d<=len(req),("degree",line,x,d))
        for j,y in enumerate(sorted(req,key=req.get)):
            who=x if j<d else y
            bags[who].append((min(line[x],line[y]),max(line[x],line[y])))
            if who==y:
                req[y]-=1
    for i,bag in enumerate(bags):
        need(len(bag)==sizes[i], "assignment")
        for k in range(0,len(bag),cap):
            yield line[i],bag[k:k+cap]


def balanced(line,C):
    l=len(line)
    total=l*(l+1)//2
    if l<2*C:
        sizes=[total//l+(j<total%l) for j in range(l)]
    else:
        sizes=[0]*l
        for r in range(0,total,C):
            sizes[(r//C)%l]+=min(C,total-r)
    return list(tour(line,sizes,C))


def slots3(n):
    c=defaultdict(int,counts(n))
    d=sum(max(0,(l*(l+1)+7)//8-l)*count for l,count in c.items())
    D=(n+d+3)//4
    M=c[2]+c[3]+c[5]
    B=c[3]+2*c[4]+3*c[5]+5*c[6]+d+sum(l*v for l,v in c.items() if l>=7)
    y=max(0,B-D)
    x=max(0,B+M+y-2*D)
    need(x+y<=c[3], ("slots3",n,x,y,c[3]))
    return x,y


def line3(line,mode):
    l=len(line)
    if l>=7:
        return balanced(line,4)
    if l==5 or l==6:
        return list(tour(line,[1,2,4,4,4] if l==5 else [1,4,4,4,4,4],4))
    if l==4:
        a,b,c,d=line
        return [(a,[(a,a)]),(d,[(d,d)]),
                (b,[(b,b),(a,b),(a,c),(a,d)]),(c,[(c,c),(b,c),(c,d),(b,d)])]
    if l==3 and mode=='pairs':
        return list(tour(line,[2,2,2],2))
    if l==3 and mode=='center':
        a,b,c=line
        return [(a,[(a,a)]),(c,[(c,c)]),(b,[(b,b),(a,b),(b,c),(a,c)])]
    return [(a,[(a,b) for b in line[i:]]) for i,a in enumerate(line)]


def jobs2(n,D):
    """Start by assigning as many two-word jobs as possible on long chains."""
    limit=D
    for line in sorted(chains(n),key=len,reverse=True):
        if len(line)==3 and n==8:
            jobs=list(tour(line,[2,2,2],2))
        else:
            jobs=[]
            for i,a in enumerate(line):
                for j in range(i,len(line),2):
                    jobs.append((a,[(a,b) for b in line[j:j+2]]))
        local=[]
        for p,bag in jobs:
            if len(bag)==2 and limit:
                limit-=1
                local.append((line[0],p,bag))
            else:
                local.extend((line[0],p,[w]) for w in bag)
        need(len(local)<=D, ("two-probe degree",n,line))
        yield from local
    yield 0,None,[ZERO]


def jobs(n,t,D):
    if t==2:
        return list(jobs2(n,D))
    C=1<<(t-1)
    out=[(0,None,[ZERO])]
    x,y=slots3(n) if t==3 else (0,0)
    for line in chains(n):
        if t==3:
            mode='start'
            if len(line)==3:
                if x:
                    mode='center'
                    x-=1
                elif y:
                    mode='pairs'
                    y-=1
            loc=line3(line,mode)
        elif len(line)<=C:
            loc=[(a,[(a,b) for b in line[i:]]) for i,a in enumerate(line)]
        else:
            loc=balanced(line,C)
        out.extend((line[0],p,bag) for p,bag in loc)
    return out


def coloring(edges,D):
    """Two-color exchanges on a bipartite multigraph; each job is one edge."""
    used=defaultdict(dict)
    colors=[]
    ends=[]
    for k,(left,right) in enumerate(edges):
        u,v=(0,left),(1,right)
        ends.append((u,v))
        a=next(i for i in range(D) if i not in used[u])
        if a in used[v]:
            b=next(i for i in range(D) if i not in used[v])
            path=[]
            w=u
            current=b
            while current in used[w]:
                j=used[w][current]
                path.append(j)
                l,r=ends[j]
                w=l if w==r else r
                need(w!=v,"parity")
                current=a+b-current
            for j in path:
                for w in ends[j]:
                    del used[w][colors[j]]
            for j in path:
                colors[j]=a+b-colors[j]
                for w in ends[j]:
                    used[w][colors[j]]=j
            a=b
        need(a not in used[u] and a not in used[v],"color")
        used[u][a]=used[v][a]=k
        colors.append(a)
    return colors


def subtree(line,bag,depth):
    if len(bag)==1:
        return bag[0]
    for p in line:
        yes=[x for x in bag if is_one(x,p)]
        no=[x for x in bag if not is_one(x,p)]
        if min(len(yes),len(no))==len(bag)//2:
            need(depth>0,bag)
            return (p,subtree(line,no,depth-1),subtree(line,yes,depth-1))
    raise AssertionError(("cannot split",bag))


def compile_book(n,t):
    """Shared deterministic tables only; cost independent of the particular word."""
    D=optimal(n,t)
    if quick(n,t):
        return None
    entries={}
    trees=[None]*D
    if t<=1:
        items=list(codes(n))
        for g in range(D):
            bag=items[g*(t+1):(g+1)*(t+1)]
            trees[g]=subtree(range(2,n+1),bag,t)
            for w in bag:
                entries[w]=g
        return entries,trees
    items=jobs(n,t,D)
    # One null-probe default, then the t positive slots from largest to smallest.
    # Move the all-zero word to the last available slot even when there is slack.
    items.sort(key=lambda z:(-len(z[2]),z[0]==0))
    need(items[-1][0]==0, 'empty')
    assigned=[i//D for i in range(len(items)-1)]+[t]
    need(all(slot<=t and len(item[2])<=1<<max(0,t-slot-1)
             for item,slot in zip(items,assigned)),"capacity")
    cols=coloring([(item[0],slot) for item,slot in zip(items,assigned)],D)
    lines={line[0]:line for line in chains(n)}
    for (chain,p,bag),slot,g in reversed(list(zip(items,assigned,cols))):
        for w in bag:
            need(w not in entries,"twice")
            entries[w]=g
        if slot==t:
            trees[g]=bag[0]
        else:
            need(all(is_one(w,p) for w in bag),"pivot")
            trees[g]=(p,trees[g],subtree(lines[chain],bag,t-slot-1))
    need(len(entries)==words(n) and all(trees),"table")
    return entries,trees


class Raw:
    """Packed raw input has n independently addressable bits (a promise on words).
    The reader only gets the bit probe interface and an advice state.
    """
    def __init__(self,n,t):
        self.n,self.t,self.D=n,t,optimal(n,t)
        self.book=compile_book(n,t)

    def encode(self,w):
        if len(w)!=self.n:
            raise ValueError("length")
        shape=Shape.parse(w)
        code=shape.a,shape.h
        return first_slot(self.n,self.t,code) if self.book is None else self.book[0][code]

    def recover(self,state,bit):
        if not 0<=state<self.D:
            raise ValueError("state")
        if self.book is None:
            a,b=quick_decode(self.n,self.t,state,bit)
        else:
            node=self.book[1][state]
            while len(node)==3:
                pos,no,yes=node
                node=yes if bit(pos) else no
            a,b=node
        return Shape(self.n,a,b)

    def read(self,state,bit,column,word):
        return self.recover(state,bit).read(column,word)
