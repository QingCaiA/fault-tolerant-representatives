"""边界与计数归约。纯标准库，直接运行可重算。"""
import math
from itertools import combinations
from strip import Plan, family_a
from raw_edges import solve

def check(ok, *args):
    if not ok:
        raise AssertionError(args)


def twin(n, flip):
    """偶数长度，同一原边图两种命名，保持所有查询的原解数。"""
    names={}
    for i in range(1,n,2):
        names['U'+str(i)] = names['V'+str(i+1)] = 'f'
        names['D'+str(i+int(flip))] = names['V'+str(i+(0 if flip else 2))] = 'g'
    return names


def encoded(v, edges, t=None):
    """返回同一梯图、基础边名、添名后边名。原图顶点 0,...,v-1。
    t=None 用内部竖边仅保留首末缺口。整数 t>=1 全部仅命名横边。
    """
    m=len(edges)
    if m<1 or v<2 or t is not None and t<1:
        raise ValueError('require at least one edge, t positive if given')
    d=2*m+1 if t is None else 2*(m+2*t-1)+1
    # A common extra name on adjacent blocks contributes one separate row.
    old={'D1':'adj','D2':'adj'}
    add={}
    def pin(dst, j, name):
        e='U'+str(j)
        check(e not in old and e not in add,e)
        dst[e]=name
    a=2*m+1
    for i in range(v):
        b=a+d
        pin(add,a,'z')
        pin(add,b,'z')
        if t is None:
            for j in range(a+2,b-1,2):
                add['V'+str(j+1)]='z'
        for e,edge in enumerate(edges,1):
            f='e'+str(e)
            pin(old,a-2*e,f)
            pin(old,b+2*e,f)
            if i in edge:
                pin(old,a+2*((t or 0)+e)-1,f)
        a=b+4*m+2
    return b+2*m,old,old|add


def difference(v,edges,t=None):
    n,old,new=encoded(v,edges,t)
    a,b=Plan(n,old),Plan(n,new)
    check(a.extra==b.extra==(0,1),n)
    return b.count(0)-a.count(0)


def independent(v,edges):
    return sum(all(not (((s>>a)&1) and ((s>>b)&1)) for a,b in edges) for s in range(1<<v))


def upper(D):
    return max(2**((D-5*b)//3)*3**b for b in range(min(2,D//5)+1))


def run():
    pairs=[]
    for n in range(2,11,2):
        a,b=(solve(n,twin(n,flip)) for flip in (False,True))
        check((a['shortest'],b['shortest'])==(1,2),n)
        check(all(h.bit_count()==b['answers'][q].bit_count() and
                  (not q[0] or h.bit_count()==1) for q,h in a['answers'].items()),n)
        pairs.append(dict(n=n,queries=len(a['answers']),A=twin(n,False),B=twin(n,True)))
    tiny=[]
    for e in ('D1','D2'):
        raw=solve(2,{'U1':'f','V2':'f',e:'g'})
        tiny.append([raw['shortest'],[h.bit_count() for h in raw['answers'].values()]])
    check(tiny[0][0]==1 and tiny[1][0]==2 and tiny[0][1]==tiny[1][1],tiny)
    tests=[]
    for v in range(2,5):
        all_edges=list(combinations(range(v),2))
        for size in range(1,len(all_edges)+1):
            for edges in combinations(all_edges,size):
                expected=independent(v,edges)
                two=difference(v,edges)
                ys=[difference(v,edges,t) for t in range(1,v+2)]
                diff=ys[:]
                while len(diff)>1:
                    diff=[y-x for x,y in zip(diff,diff[1:])]
                check(two==expected and diff[0]==math.factorial(v)*expected,v,edges,ys,expected)
                tests.append(dict(v=v,edges=edges,IS=expected,difference=two,interpolation=ys))
    # For the one-name maximum check unrestricted compositions of the available distance.
    vals=[1]
    for D in range(1,351):
        vals.append(max(vals[D-d]*((d+1)//2) for d in range(1,D+1)))
        check(vals[-1]==upper(D),D)
    checks=[]
    a,b=0,1
    for n in range(1,12):
        a,b=b,a+b
        if n>=2:
            res=solve(n,family_a(n))
            check(res['baseline']==a+b-1 and len(res['rows'])==a+b,n)
            checks.append([n,res['baseline'],res['shortest']])
    print('PASS',len(tests),'graphs, both reductions;',len(pairs),'pairs;',len(vals)-1,'distance budgets')
    print('triangle',tests[7], 'tiny',tiny)

if __name__=='__main__':
    run()
