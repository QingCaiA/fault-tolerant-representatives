"""Independent referee checks for Volume I. Standard Python 3.11. No imports from the book."""
from itertools import combinations, combinations_with_replacement, product
from collections import Counter
from functools import lru_cache
import json

def ensure(cond, detail):
    if not cond:
        raise ValueError(detail)

# Eligibility matrices. An indispensable menu cannot have three rows of
# one type. Each would have to survive while a single failure removes
# both other rows, so the other labels must agree separately for each row.
# Two indispensable rows of a type have distinct nonempty labels.
# Use a restricted-growth string for a partition into equal labels. Zero
# denotes a row with no failure label.
def shapes():
    out=set()
    for mult in product(range(3),repeat=3):
        types=tuple(i for i,n in enumerate(mult) for _ in range(n))
        def rec(names):
            j=len(names)
            if j==len(types):
                out.add(tuple(zip(types,names)))
                return
            for a in range(2+max(names,default=0)):
                if mult[types[j]]==2:
                    if not a:continue
                    if j and types[j-1]==types[j] and names[-1]==a:continue
                rec(names+(a,))
        rec(())
    return sorted(out,key=len,reverse=True)

def eligible_score(rows): # patterns of private tests for each of 8 column types
    ans=[]
    for p in range(8):
        s=0
        for f in range(1,8): # 7 includes a no-op test
            survivors=[i for i,(x,z) in enumerate(rows) if (p>>x)&1 and f!=z]
            if len(survivors)==1:s|=1<<survivors[0]
        ans.append(s)
    return ans,(1<<len(rows))-1,len(rows)

def graph_formula(M):
    V=[(r,j) for j in range(3) for r in range(3) if M[j]>>r&1]
    n=len(V)
    best=0
    for mask in range(1<<n):
        idx=[i for i in range(n) if mask>>i&1]
        if 2*len(idx)<=best:continue
        parent=list(range(2*n))
        def find(i):
            while parent[i]!=i:i=parent[i]
            return i
        nonisol=set()
        for i,j in product(idx,repeat=2):
            if i!=j and M[V[j][1]]>>V[i][0]&1:
                nonisol.add(i);nonisol.add(j)
                parent[find(i)]=find(n+j)
        if all(find(i)!=find(n+i) for i in idx):
            best=max(best,2*len(idx)-len(nonisol))
    return best

def check_12():
    instances=[eligible_score(rows) for rows in shapes()]
    hist=Counter()
    for M in product(range(8),repeat=3):
        a,b,c=M
        val=next(k for v,s,k in instances if v[a]|v[b]|v[c]==s)
        ensure(graph_formula(M)==val,('F1',M,val))
        hist[val]+=1
    return {'matrices':sum(hist.values()),'canonical_candidate_sequences':len(instances),'F1':dict(sorted(hist.items()))}

# One active layer, two common names and one private name at each leaf.
# Row bits indicate avoided names. No row has to be selected in advance.
# Require both public names to actually occur, and every test to be feasible.
# A private name may be absent, in which case its test is automatic.
def menus():
    for n in (1,2,3):
        for A in combinations(range(8),n):
            if not any(a&4 for a in A):continue
            if not all(any(a&i for a in A) and any(not (a&i) for a in A) for i in (1,2)):continue
            t=min(k for k in range(1,n+1) if any(cover(S)==7 for S in combinations(A,k)))
            for b in range(t,n+1):yield A,t,b

def cover(choices):
    v=0
    for x in choices:v|=x
    return v
@lru_cache(None)
def relations(A,k,b):
    E=X=False
    for l in combinations_with_replacement(A,k):
        if len(set(l))>b or cover(l)!=7:continue
        E|=any(x&3==3 for x in l)
        X|=any(i!=j and l[i]&1 and l[j]&2 for i,j in product(range(k),repeat=2))
    return E,X

def check_63():
    leaves=list(menus())
    out=Counter()
    for (L,t,b),(R,u,c) in product(leaves,repeat=2):
        k=max(t,u)
        e,x=relations(L,k,b); f,y=relations(R,k,c)
        predict=k if e and f or x and y else k+1
        def direct():
            rows=[(i,j,(i&j&3)|(i&4)|((j&4)<<1)) for i,j in product(L,R)]
            for n in range(1,len(rows)+1):
                for s in combinations(rows,n):
                    if len({p[0] for p in s})<=b and len({p[1] for p in s})<=c and cover(p[2] for p in s)==15:return n
        actual=direct()
        ensure(actual==predict,('cycle',L,R,b,c,k,actual,predict))
        out[(k,actual)]+=1
    return {'local_menus_with_budget':len(leaves),'ordered_products':sum(out.values()),'k_to_opt':{str(k)+'->'+str(v):a for (k,v),a in sorted(out.items())}}

# Check the distinction between a matching and a perfect matching.
def check_54():
    # Persons 0 and 1, time slots 0 and 1, providers 0 and 1.
    # Person 0 is primary and has the only record carrying service S.
    records=[(0,0,0,1),(0,1,0,0),(1,0,0,0),(1,0,1,0)]
    full=[s for s in combinations(records,2) if all(len({x[j] for x in s})==2 for j in range(3))]
    ensure(len(full)==1 and not any(z for row in full for *_,z in row),'physical')
    relaxed=[x for x in records if x[0]==0 and x[-1]]
    ensure(len(relaxed)==1,'local')
    return {'legal_schedules':full,'primary_survives_nonperfect_filter':relaxed,'demand_satisfied_by_complete_schedule':False}

if __name__=='__main__':
    print(json.dumps({'1.2':check_12(),'6.3':check_63(),'5.4 wording':check_54()},indent=2))
