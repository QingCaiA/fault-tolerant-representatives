"""Independent witness verification from disjunctions of original eligible rows."""
import json, sys, random
from pathlib import Path
from itertools import combinations
from collections import Counter
from construct import choose, save, covers, normalized, require
root=Path(__file__).resolve().parent
eleven=[
 [7,56,448],[200,273,38],[11,276,224],[321,26,164],[193,290,28],
 [97,22,392],[49,266,196],[137,50,324],[133,274,104],[19,76,416],[7,56,448]]
def ground(g):
    return [[tuple(j for j in range(9) if x>>j&1) for x in b] for b in g]
def direct(g,expected):
    # Rearranging the row numbering is not used. Enumerate every column and budget.
    n=len(g)
    columns=[set() for _ in g]
    total=0
    for d in range(3):
        for q in combinations(range(9),d):
            ban=sum(1<<i for i in q)
            surviving=[sum((1<<(3*i+j)) for j,x in enumerate(a) if not x&ban) for i,a in enumerate(g)]
            require(min(surviving)>0,'bad original menu')
            # For ban size d, a subset of any size >=d+1 contains d+1 eligible positions.
            for S in combinations(range(n),d+1):
                columns[S[-1]].add(sum(surviving[i] for i in S))
            total+=sum(1 for s in range(1,1<<n) if s.bit_count()>d)
    end=[];count=0
    for row in columns:
        thin=[]
        for a in sorted(row,key=lambda x:(x.bit_count(),x)):
            if all(a&b!=b for b in thin):thin.append(a)
        end.append(thin)
    def solve(i,t):
        nonlocal count
        count+=1
        if t.bit_count()+n-i>expected-1:return
        if i==n:raise RuntimeError(('shorter table',g,t))
        for v in (1,2,3,4,5,6,7):
            u=t|(v<<(3*i))
            if all(u&b for b in end[i]):solve(i+1,u)
    solve(0,0)
    G=normalized(ground(g))
    picked=save(G,3*n-expected)
    require(picked is not None and sum(map(len,picked))==expected,'no optimum')
    require(save(G,3*n-expected+1) is None,'unexpected higher saving')
    T=[(p,j) for p,z in enumerate(picked) for j in z]
    C=[(set(i for i in range(n) if s>>i&1),min(2,s.bit_count()-1)) for s in range(1,1<<n)]
    require(covers(G,C,T),'invalid restored table')
    witness=sum(1<<(3*i+j) for i,j in T)
    require(all(witness&b for row in columns for b in row),'witness violates a clause')
    broken=0
    for p,j in T:
        trial=witness^(1<<(3*p+j))
        require(any(not trial&b for row in columns for b in row),'deletion did not fail')
        broken+=1
    return dict(masks=g,rows=ground(g),cost=expected,kept=picked,all_tests=total,
       tight_clauses=sum(map(len,columns)),states=count,deleted_failures=broken)
def random_tests():
    rng=random.Random(863321)
    dup=0
    for t in range(120):
        n=rng.randrange(1,11)
        g=[]
        for i in range(n):
            pts=rng.sample(range(9+t%25),9)
            g.append([pts[3*j:3*j+rng.randrange(1,4)] for j in range(3)]+[[90+i]])
        pos=[rng.randrange(n) for _ in range(6+t%7)]
        C=[]
        for _ in range(9):
            sub=rng.sample(pos,rng.randrange(1,len(pos)+1))
            C.append((set(sub),rng.randrange(min(3,len(sub)))))
        T=choose(g,C,pos)
        require(all(j<3 and p in pos for p,j in T) and len(set(T))==len(T),'row identity')
        dup+=len(set(pos))<len(pos)
    caught=0
    for g,C,ps in [([[[0],[1],[]]],[],[0]*6),([[[0],[1],[1]]],[],[0]*6),
       ([[[0],[1],[2]]],[([0],3)],[0]*6),([[[0],[1],[2]],[[0],[1],[2]]],[([1],1)],[0]*5+[1])]:
        try:choose(g,C,ps)
        except ValueError:caught+=1
    require(caught==4,'broken inputs')
    return dict(random=120,with_repeats=dup,invalid_rejected=caught)
def run(out,source):
    cases=json.loads(source.read_text('utf8'))
    data={'prefix':[direct(eleven[:m],3*m-5) for m in range(6,12)],
          'five':[direct(c['masks'],11) for c in cases], 'construction':random_tests()}
    require(len(cases)==58,'orbit count')
    print(len(cases),[r['cost'] for r in data['prefix']],data['construction'],flush=True)
    out.write_text(json.dumps(data,ensure_ascii=False,indent=1)+'\n','utf8')
if __name__=='__main__':run(Path(sys.argv[1]),Path(sys.argv[2]) if len(sys.argv)>2 else root/'evidence/exact/catalogue.json')

