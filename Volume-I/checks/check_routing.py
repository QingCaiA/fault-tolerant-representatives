"""Finite cross-checks for Resource Allocation and Matching I. Run with assertions enabled."""
if not __debug__:
    raise RuntimeError("Run without -O.")
from itertools import product, combinations
optional = [(0,2),(1,3),(0,4),(1,4),(4,2),(4,3)]
checks = nrows = 0
for flags in product(range(2),repeat=6):
    E={(0,3),(1,2)} | {e for e,b in zip(optional,flags) if b}
    straight=(flags[0] and flags[1] or flags[0] and flags[3] and flags[5] or flags[1] and flags[2] and flags[4])
    E.update([(10,0),(10,1),(2,10),(3,10)])
    for i in range(5):
        E.update([(5+i,i),(5+i,5+i),(i,5+i)])
    for sink in [2,3]:
        masks=[]
        def perm(i,used,marks):
            if i==11:
                masks.append(marks)
                return
            for a,b in E:
                if a!=i or used>>b&1: continue
                bit=0
                if i>=5 and i<10:
                    if i==b: bit=1<<(i-5)
                    if i==5 and b==0: bit=32
                    if i==sink+5 and b==sink: bit=64
                perm(i+1,used|1<<b,marks|bit)
        perm(0,0,0)
        pairs=[(a,b) for a,b in combinations(masks,2) if a&b==0]
        assert 0 not in masks and pairs
        EQ=any(a&96==0 or b&96==0 for a,b in pairs)
        NE=any((a&32==0 and b&64==0) or (a&64==0 and b&32==0) for a,b in pairs)
        assert (EQ if sink==2 else NE)==bool(straight)
        assert (NE if sink==2 else EQ)
        checks+=1
        nrows+=len(masks)
print('q2 cases, permutation instances', checks,nrows)
n=10
words=[w for w in product(range(2),repeat=n) if not any(a*b for a,b in zip(w,w[1:]))]
svc={x:sum((a^b)<<i for i,(a,b) in enumerate(zip(x,x[1:]))) for x in words}
lex=set(); force=set(); cnt=0
for f in range(-1,n-1):
    usable=[x for x in words if f==-1 or not(x[f] or x[f+1])]
    for p in range(1<<(n-1)):
        hits=[x for x in usable if svc[x]&p==p]
        if hits:
            cnt+=1
            lex.add(hits[0])
            if len(hits)==1: force.add(hits[0])
print('ladder N, feasible, lex, forced, service classes',len(words),cnt,len(lex),len(force),len(set(svc.values())))
