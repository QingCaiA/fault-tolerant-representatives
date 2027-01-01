from itertools import permutations,product
def seeds():
 """One matrix per orbit under left/right S3 and transposition."""
 seen=set()
 P=list(permutations(range(3)))
 for m in product([s for s in product(range(4),repeat=3) if sum(s)<=3],repeat=3):
    if m in seen or max(map(sum,zip(*m)))>3:continue
    for t in m,tuple(zip(*m)):
     seen.update(tuple(tuple(t[i][j] for j in q) for i in p) for p in P for q in P)
    a=[7,56,448];b=[0]*3
    for i,row in enumerate(m):
        p=i*3
        for j,x in enumerate(row):
            b[j]|=((1<<x)-1)<<p
            p+=x
    p=9
    for j in range(3):
        x=3-b[j].bit_count()
        b[j]|=((1<<x)-1)<<p
        p+=x
    yield (p-9,sum(c==0 for row in m for c in row),*b)
if __name__=='__main__':
 for i,s in enumerate(sorted(seeds())):print(i,*s)
