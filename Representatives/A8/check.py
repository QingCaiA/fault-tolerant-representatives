"""Full enumeration of projected dictionaries for small rectangular examples.
The independent star scenario costs one extra slot and one extra row.
"""
from itertools import combinations,product

def frontier(k,l):
    u,v=(k-1).bit_length(),(l-1).bit_length()
    words=set()
    for x in product(range(2),repeat=2*u*v):
        covers=[]
        for i in range(k):
            mask=0
            for j in range(l):
                if all(x[2*(h*v+t)+(((i>>h)^(j>>t))&1)]==((i>>h)&1)
                       for h,t in product(range(u),range(v))):
                    mask|=1<<(i*l+j)
            if mask:
                covers.append(mask)
        for cost in range(1,len(covers)+1):
            for rows in combinations(covers,cost):
                words.add((sum(rows),cost))
    full=(1<<(k*l))-1
    old={0:0}
    answer=[]
    for p in range(1,k+1):
        nxt=dict(old)
        for done,value in old.items():
            for m,cost in words:
                key=done|m
                nxt[key]=min(nxt.get(key,k*l+1),value+cost)
        old=nxt
        expected=None if p<l else (k if p==k else p-l+(k-p+l)*l)
        if old.get(full)!=expected:
            raise ValueError(k,l,p,old.get(full),expected)
        answer.append(expected)
    print(k,l,answer)

for k,l in [(3,2),(4,2),(4,3),(5,2)]:
    frontier(k,l)
