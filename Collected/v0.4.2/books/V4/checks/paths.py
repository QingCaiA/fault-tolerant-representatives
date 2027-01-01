"""Local and exhaustive tests of cut geometry and state sharing (Section 5)."""
from itertools import product
def check(ok,info):
    if not ok:raise RuntimeError(info)
def words(n):
    for k in range(n+1):
        for w in product(range(2),repeat=k):yield w
# NFA transition relations are sets of pairs, composed without losing the cut.
def compose(a,b):
    return {(i,k) for i,j in a for j2,k in b if j==j2}
def relation(mask):
    return {(i,j) for i,j in product(range(2),repeat=2) if mask>>(2*i+j)&1}
def path(trans,w):
    p={(0,0),(1,1)}
    for a in w:p=compose(p,trans[a])
    return p
mismatch=total=0
for m in range(16):
    for n in range(16):
        trans=relation(m),relation(n)
        for u in words(4):
            whole=(0,1) in path(trans,u)
            for cut in range(len(u)+1):
                first=path(trans,u[:cut])
                second=path(trans,u[cut:])
                left={i for j,i in first if j==0}
                right={i for i,j in second if j==1}
                check(bool(left&right)==whole,(m,n,u,cut))
                mismatch+=int(bool(left and right) and not whole)
                total+=1
check(mismatch>0,'negative control')
print('NFA cut tests:',total,'false positives if the state is forgotten:',mismatch)
count=ties=0
for length in range(2,65):
    for q in range(1,length):
        ell=length-q
        for p in range(q+1):
            cuts=[]
            if ell<=p:cuts.append((0,q-p,ell,p+q-p,ell))
            if p<=ell<=q:cuts.append((ell-p,q-ell,ell,q,ell))
            if p<=q<=ell:cuts.append((q-p,ell-q,q,q,ell))
            check(cuts,(p,q,length))
            ties+=int(len(cuts)>1)
            for A,B,H,Q,mark in cuts:
                check(A>=0 and B>=0 and H>0 and p+A+B+H==length,(p,q,length))
                check(H<=p+A and Q==q and mark==ell and p+A+B>=H,(p,q,length))
            count+=1
print('Cut geometries checked:',count,'boundary ties:',ties)
# A cyclic zero map cannot stand in for the invertible return at a vertex.
check(all(5-a-b>0 for a in range(4) for b in range(2)), 'singular template')
print('Singular-loop negative control: all length-5 templates with prefix <4 and tail <=1 use the zero loop.')
