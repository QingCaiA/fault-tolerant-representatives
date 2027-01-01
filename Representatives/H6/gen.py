from itertools import product, combinations_with_replacement,permutations
import sys
from pathlib import Path
def dot(i,j):return (i&j).bit_count()%2
def encode(p):return sum(x*3**i for i,x in enumerate(p))
def generate(C,path):
    n=len(C)
    V=range(1,8)
    D=[[v for v in V if dot(v,j)] for j in C]
    choices=[list(combinations_with_replacement(d,2))+[(a,0) for a in d]+[(a,-1) for a in d] for d in D]
    def profile(u):return tuple(min(2,sum(u[v] for v in d)) for d in D)
    raw=[(0,*u) for u in product(range(3),repeat=7)]
    raw.sort(key=profile)
    U=list(map(profile,raw))
    P=sorted(set(U))
    assert len(P)<=128
    neigh=[0]*3**n
    for g in product(range(3),repeat=n):
        neigh[encode(g)]=sum(1<<i for i,q in enumerate(P) if all(x+y>=2 for x,y in zip(g,q)))
    def step(j,a,b,u,t):
        if b<0:
            return 3**j*(1+int(u[a]>0))
        elif not b:
            if t==0:return 2187
            y=min(t,1+(u[a]>0))
        else:y=u[a] if a==b else (u[a]>0)+(u[b]>0)
        assert y<=t
        return 3**j*y
    put=[[[step(j,a,b,u,t[j]) for u,t in zip(raw,U)] for a,b in pairs] for j,pairs in enumerate(choices)]
    bump=[[3**j*int(p[j]<2) for p in U] for j in range(n)]
    pair=[[[int(u[a]>0 or u[b]>0) for u in raw] for a,b in pairs[:10]] for pairs in choices]
    act=[];val=[]
    for a,b,c in permutations(V,3):
        if a^b==c:continue
        f=[0,a,b,a^b,c,a^c,b^c,a^b^c]
        if {f[i] for i in C}!=set(C):continue
        h=[next(t for t in range(8) if dot(t,a)+2*dot(t,b)+4*dot(t,c)==v) for v in range(8)]
        assert all(dot(h[v],f[j])==dot(v,j) for v in V for j in V)
        action=[C.index(f.index(j)) for j in C]
        act.append(action)
        def trans(x,y):
            if y<=0:return h[x],y
            return tuple(sorted([h[x],h[y]]))
        val.append([[choices[j].index(trans(*p)) for p in choices[i]] for j,i in enumerate(action)])
    def table(a):return '{'+','.join(table(x) if isinstance(x,list) else str(x) for x in a)+'}'
    with path.open('w',encoding='ascii') as out:
        print('enum { N=%d, B=%d, PERMS=%d, PN=%d, NS=%d };'%(n,len(choices[0]),len(act),len(P),len(neigh)),file=out)
        for name,data in [('us[MAX]',list(map(encode,U))),('put[N][B][MAX]',put),('bump[N][MAX]',bump),('pair[N][10][MAX]',pair),('act[PERMS][N]',act),('val[PERMS][N][B]',val)]:
            print('static const unsigned short',name,'=',table(data),';',file=out)
        for name,shift in [('hi',64),('lo',0)]:
            print('static const U',name+'[NS] =',table([str(x>>shift & (2**64-1))+'ULL' for x in neigh]),';',file=out)
if __name__=='__main__':
    generate(tuple(map(int,sys.argv[1])),Path(sys.argv[2]))
