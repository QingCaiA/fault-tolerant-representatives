"""Stand-alone checks from mex, edge matchings and optimal-witness hitting sets."""
from functools import lru_cache
from itertools import combinations, product, permutations
from math import comb

def subsets(ls,d):
    return (s for i in range(d+1) for s in combinations(ls,i))

def bits(x):
    while x:
        b=x&-x
        yield b.bit_length()-1
        x-=b

def minimal(edges):
    ans=[]
    for edge in sorted(set(edges),key=int.bit_count):
        if all(x&edge!=x for x in ans):
            ans.append(edge)
    return ans

def minhit(edges):
    edges=minimal(edges)
    assert all(edges)
    used={}
    for i,edge in enumerate(edges):
        for vertex in bits(edge):
            used[vertex]=used.get(vertex,0)|(1<<i)
    by_edge=[set(used[v] for v in bits(e)) for e in edges]
    # Solve connected components separately so their costs add.
    components=[]
    rest=(1<<len(edges))-1
    while rest:
        pending=rest&-rest
        reached=0
        while pending:
            ix=(pending&-pending).bit_length()-1
            reached|=1<<ix
            for incidence in by_edge[ix]:
                pending|=incidence
            pending&=~reached
        components.append(reached)
        rest&=~reached
    @lru_cache(None)
    def solve(mask):
        if not mask:return 0
        ix=(mask&-mask).bit_length()-1
        options=set(x&mask for x in by_edge[ix])
        top=[x for x in options if not any(x!=y and x&y==x for y in options)]
        return 1+min(solve(mask&~x) for x in top)
    return sum(solve(c) for c in components)

def game(m):
    w=('0011'*m+'2233'*(m-1)+'223')
    n=len(w)
    allowed=[e for e in range(1,n) if all(y!=w[(x+e)%n] for x,y in enumerate(w))]
    edges=[sum(1<<e for e in allowed if u>=e and int(w[u-e])==j) for u,y in enumerate(w) for j in range(int(y))]
    sols=[0]
    for edge in minimal(edges):
        sols=minimal((z|(1<<e)) for z in sols for e in bits(edge))
    return {tuple(bits(z)) for z in sols}

def types(m):
    M=4*m
    S=(2,M-1,M+1)
    U=[(2,M-2,M,M+1+4*i) for i in reversed(range(m))]
    V=[(2,4*i+2,M-1,M,M+1+4*j) for i in range(1,m-1) for j in range(1,i+1)]
    V.sort(key=lambda tup:(tup[1]+M-1!=tup[-1],tup[1],tup[-1]))
    return [S],U,V

def table(rows,labels,d,demands=(0,)):
    indexes=[0]*len(rows)
    marks={l:0 for l in labels}
    costs={}
    for i,(c,marks_i,identity) in enumerate(rows):
        mask=1<<i
        indexes[i]=identity
        costs[c]=costs.get(c,0)|mask
        for l in marks_i:marks[l]|=mask
    eq=[]
    for p in demands:
        ok=(1<<len(rows))-1 if p==0 else marks[p]
        blocks=[costs[c]&ok for c in sorted(costs)]
        for fail in subsets(marks,d):
            bad=0
            for l in fail: bad|=marks[l]
            for layer in blocks:
                won=layer&~bad
                if won: eq.append(won);break
    return list(set(eq)),indexes

def game_table(m,s,t,full_orders=False):
    S,U,V=types(m)
    order=S+U+V
    assert set(order)==game(m)
    M=4*m
    def encoded(b,e):
        return (b if e in [2,M-2,M-1,M,M+1] else -1,e)
    local=[[{encoded(b,e) for e in choice} for choice in order] for b in range(s)]
    labels=set().union(*(set.union(*ls) for ls in local))
    rows=[]
    for idxs in product(range(len(order)),repeat=s):
        ls=[local[b][z] for b,z in enumerate(idxs)]
        support=set.union(*ls)
        cost=sum(map(len,ls))
        if len(support)==cost:rows.append((cost,support,idxs))
    edges,ids=table(rows,labels,t)
    count=minhit(edges)
    first=len({e&-e for e in edges})
    print("boards",m,s,t,"valid tuples",len(rows),"distinct optimal sets",len(edges),"minhit",count,"fixed",first,flush=True)
    if full_orders:
        # Distinct costs 3,4,5 and board symmetry reduce only if each board has
        # the same type across a given optimal set. Check this directly first.
        words=[[ids[i] for i in bits(e)] for e in edges]
        for winners in words:
            assert len({tuple(len(order[j]) for j in w) for w in winners})==1
        ranks=[(0,)+l+r for l in permutations(range(len(U))) for r in permutations(range(len(V)))]
        best=min(len({min(winners,key=lambda w:tuple(rank[b][z] for b,z in enumerate(w))) for winners in words}) for rank in product(ranks,repeat=s))
        assert best==first
    return count,first

def rainbow(n,t):
    labels=list(range(n+3))
    rows=[]
    for (a,b),(c,d) in combinations(combinations(range(n),2),2):
        x,y=min(2,a),min(2,c)
        if len({a,b,c,d})==4 and x!=y:
            rows.append(((1<<x)+(1<<y),{a,b,c,d,n+x,n+y},None))
    eq,_=table(rows,labels,t,[0,n,n+1,n+2])
    count=minhit(eq)
    print("rainbow",n,t,"minhit",count,flush=True)
    assert (count==3*t+2)==(n>=3*t+4)
    return count

@lru_cache(None)
def R(v,a,d):
    ls=list(combinations(range(v),a))
    return minhit([sum(1<<i for i,z in enumerate(ls) if not set(z).intersection(fail)) for fail in combinations(range(v),d)])

def formula(m,s,t,lex=False):
    return 1+sum(comb(s,g)*comb(s-g,f)*(comb(t-g,f+g) if lex else R(m-1-(f==0),f+g,t-f-2*g))
        for g in range(s+1) for f in range(s-g+1) if 0<f+g and f+2*g<=t)

if __name__=="__main__":
    for m in range(3,21):assert game(m)==set(sum(types(m),[]))
    print("mex words m=3..20 passed",flush=True)
    for m,s,t in [(3,1,0),(3,2,1),(3,3,2),(4,1,3),(4,2,3),(5,2,4),(6,1,5),(7,4,4)]:
        actual=game_table(m,s,t,m<=4)
        assert actual==tuple(formula(m,s,t,lex) for lex in [0,1])
    for t in (1,2,3):
        for n in range(t+4,9 if t==3 else 3*t+5):
            assert rainbow(n,t)==R(n-2,2,t)+R(n-1,3,t)+R(n-2,3,t-1)
    print("all passed",flush=True)
