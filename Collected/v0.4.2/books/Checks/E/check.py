"""Independent verifier. No call to tree/solve/reader. NO is exhaustive replay."""
from itertools import product,combinations
from fractions import Fraction as F
from functools import lru_cache
from dataclasses import dataclass
from pathlib import Path
import json,sys

def need(p,msg="invalid certificate"):
    if not p:raise ValueError(msg)

def integer(x,n):
    need(type(x)==int and 0<=x<n,"index")
    return x

@dataclass(frozen=True)
class Row:
    id:tuple
    left:tuple
    right:tuple
    names:tuple
    ports:tuple
    cost:F
    mass:F
    permits:frozenset
    pins:tuple

def original(d):
    ns=d["nodes"];k=d["copies"]
    for a in [d["period"],k,d["n"],*d["budget"]]:need(type(a)==int and a>=0,"budget")
    need(d["n"]>=3+k and len(d["budget"])==5 and min(d["budget"][:3])>=1)
    used=[];leaves=[]
    def visit(i):
        node=ns[i];used.append(i)
        need(type(node["cap"])==int and node["cap"]>=0)
        if "leaf" in node:
            leaves.append(i);need(node["see"] in ["","L","R","LR"])
            for s,a,c,b in node["leaf"]:
                need(isinstance(s,str) and F(a)>0 and all(type(j)==int and 0<=j<8 for j in b))
                F(c)
        else:
            x,y=node["children"]
            need(len(node["rules"])==len({(u,v) for u,v,s,f in node["rules"]}))
            for u,v,s,f in node["rules"]:
                need(all(type(j)==int and 0<=j<8 for j in f))
            for j in (x,y):visit(integer(j,i))
    visit(len(ns)-1)
    need(sorted(used)==list(range(len(ns))))
    need(all(isinstance(x,str) for w in d["occ"].values() for x in w))
    pins={i:ns[i]["pin"] for i in leaves if "pin" in ns[i]}
    need(len({v[0] for v in pins.values()})==len(pins))
    for i,(j,s) in pins.items():
        need(3+k<=j<d["n"] and len(s)==len(ns[i]["leaf"]) and not set(s)-set("01*"))
    rows=[]
    for tup in product(*(range(len(ns[i]["leaf"])) for i in leaves)):
        choice=dict(zip(leaves,tup))
        state=[];ports=[];a=F(1);c=F(0);allowed=set(range(8))
        for i,v in enumerate(ns):
            if "leaf" in v:
                s,w,t,f=v["leaf"][choice[i]]
                a*=F(w);c+=F(t);ports.append((choice[i],))
            else:
                x,y=v["children"]
                found=[(s,f) for l,r,s,f in v["rules"] if l==state[x] and r==state[y]]
                if not found:break
                s,f=found[0];ports.append(ports[x]+ports[y])
            state.append(s);allowed.difference_update(f)
        else:
            if allowed and s in d["occ"]:
                l,r=[tuple(choice[i] for i in leaves if side in ns[i]["see"]) for side in "LR"]
                fixed=tuple((j,st[choice[i]]) for i,(j,st) in pins.items() if st[choice[i]]!="*")
                rows.append(Row(tup,l,r,tuple(sorted(set(d["occ"][s]))),tuple(ports),c,a,frozenset(allowed),fixed))
    need(not k or d["budget"][1]>=len({r.right for r in rows}),"copy condition")
    return rows

def walk_tree(t,occ,names,f):
    while type(t)!=int:
        need(type(t)==list and len(t)==3 and f>0,"read budget")
        j=integer(t[0],len(names));t=t[1+int(names[j] in occ)];f-=1
    return t

def setup(d,R):
    W=sorted({r.names for r in R})
    names=sorted({x for w in d["occ"].values() for x in w})
    tests=[]
    for y,x in product([()]+W,[None]+names):
        T={i for i,r in enumerate(R) if x not in r.names and not set(r.names)&set(y)}
        tests.append((T,sum((R[i].mass for i in T),F(0))*(1<<d["copies"]),
                      min((R[i].cost for i in T),default=None)))
    return W,names,tests

def verify(d,C,optimal=False):
    R=original(d)
    W,X,tests=setup(d,R)
    need(type(C["ok"])==bool)
    if not C["ok"]:
        need(C=={"ok":False} and brute(d,R,W,X,tests) is None,"false NO")
        return "NO verified"
    need(C["originals"]==[list(r.id) for r in R])
    ids=[integer(i,len(R)) for i in C["support"]]
    need(ids and len(set(ids))==len(ids))
    S=[R[i] for i in ids]
    for j,v in enumerate(d["nodes"]):need(len({r.ports[j] for r in S})<=v["cap"],"port")
    a=[F(t) for t in C["weights"]];need(len(a)==len(S) and min(a)>0)
    need(len(C["winners"])==len(tests))
    for (T,b,c),i in zip(tests,C["winners"]):
        need(sum(x for j,x in zip(ids,a) if j in T)==b,"ledger mass")
        if T:
            integer(i,len(ids));need(ids[i] in T and S[i].cost==c,"winner")
        else:need(i is None)
    n,k=d["n"],d["copies"]
    fixed={}
    for r in S:
        for j,b in r.pins:need(fixed.setdefault(j,b)==b,"inconsistent D blocks")
    tail="".join(fixed.get(j,"*") for j in range(3+k,n))
    common=[format(t,"03b")+"0"*k+tail for t in range(8) if all(t in r.permits for r in S)]
    need(common and C["patterns"]==common and C["centre"]==common[0].replace("*","0"),"seed")
    L,H,K,f,s=d["budget"]
    pieces=[]
    def domain(mask):
        need(type(mask)==int and 0<mask<1<<len(W))
        I={j for j in range(len(W)) if mask>>j&1}
        need(all(any(x not in W[i] for i in I) for x in [None]+X))
        return I
    for item in C["sequence"]:
        if type(item)==list:
            l,r=[pieces[integer(j,len(pieces))] for j in item]
            need(l[1]==r[0],"join")
            pieces.append((l[0],r[1],l[2]+r[2]))
            continue
        I=domain(item["src"]);J=domain(item["dst"])
        pairs=item["rep"]
        rep={integer(w,len(W)):integer(i,len(R)) for w,i in pairs}
        need(len(rep)==len(pairs) and set(rep)==I)
        for w,i in rep.items():need(i in ids and W[w]==R[i].names,"anchor")
        lmap={};rmap={};keys=[tuple(key) for key in item["keys"]]
        need(len(keys)==len(R))
        for row,(l,r,z) in zip(R,keys):
            need(lmap.setdefault(row.left,l)==integer(l,L) and rmap.setdefault(row.right,r)==integer(r,H),"station")
            integer(z,K)
        slow={tuple(a):t for a,t in item["slow"]}
        fast={tuple(a):t for a,t in item["fast"]}
        need(len(slow)==len(item["slow"]) and set(slow)==set(keys))
        need(len(fast)==len(item["fast"]) and set(fast)=={keys[i] for i in rep.values()})
        for i,key in enumerate(keys):need(walk_tree(slow[key],R[i].names,X,s)==i,"archive")
        for w,i in rep.items():
            ts=fast[keys[i]]
            need(len(ts)==len(X)+1)
            for x,t in zip([None]+X,ts):
                j=walk_tree(t,W[w],X,f)
                need(j in J and x not in W[j] and set(W[j]).isdisjoint(W[w]),"reply")
        pieces.append((I,J,1))
    A,B,p=pieces[-1];need(A==B and p==C["period"] and d["period"] in (0,p),"period")
    need(len(C["open"])==len(X)+1)
    for x,i in zip([None]+X,C["open"]):need(integer(i,len(W)) in A and x not in W[i])
    if optimal:need(brute(d,R,W,X,tests)==len(ids),"not shortest")
    return f"YES h={len(ids)} p={p}"

def positive(T,tests):
    # Enumerate active constraints x_i=t at an optimum of max min x_i.
    eq={}
    for V,b,c in tests:
        u=tuple(int(i in V) for i in T)
        if not any(u) and b:return False
        if eq.setdefault(u,b)!=b:return False
    n=len(T)
    def reduce_rows(rows):
        basis={}
        for row in rows:
            for i in sorted(basis):
                if row[i]: row=[x-row[i]*y for x,y in zip(row,basis[i])]
            j=next((i for i,x in enumerate(row[:-1]) if x),None)
            if j is None:
                if row[-1]:return None
            else:basis[j]=[x/row[j] for x in row]
        return basis
    base=reduce_rows([[F(v) for v in a]+[F(0),b] for a,b in eq.items()])
    if base is None:return False
    for active in combinations(range(n),n+1-len(base)):
        B=reduce_rows(list(base.values())+[[F(i==j) for i in range(n)]+[F(-1),F(0)] for j in active])
        if not B or len(B)!=n+1:continue
        z=[F(0)]*(n+1)
        for j in reversed(range(n+1)):
            z[j]=B[j][-1]-sum(B[j][i]*z[i] for i in range(j+1,n+1))
        if min(z)>0:return True
    return False

def named(R,X,d):
    L,H,K,f,s=d["budget"]
    A=sorted({r.left for r in R});B=sorted({r.right for r in R})
    @lru_cache(None)
    def separates(g,b):
        if len(g)<2:return True
        if b==0:return False
        for x in X:
            Y=frozenset(i for i in g if x in R[i].names)
            if Y and g-Y and separates(Y,b-1) and separates(g-Y,b-1):return True
        return False
    for l in product(range(min(L,len(A))),repeat=len(A)):
        for r in product(range(min(H,len(B))),repeat=len(B)):
            pairs=[(l[A.index(row.left)],r[B.index(row.right)]) for row in R]
            for z in product(range(min(K,len(R))),repeat=len(R)):
                groups={}
                for i,key in enumerate(zip(pairs,z)):groups.setdefault(key,set()).add(i)
                g=frozenset(frozenset(U) for U in groups.values())
                if all(separates(U,s) for U in g):yield g

def row_graph(R,X,T,codes,f):
    # Original rows as vertices of each domain. No bitmap quotient.
    occ=[set(r.names) for r in R]
    V=[frozenset(g) for n in range(1,len(T)+1) for g in combinations(T,n)
       if not set.intersection(*(occ[i] for i in g))]
    @lru_cache(None)
    def doable(grp,rows,b):
        if any(all(not occ[i]&occ[j] for i in grp) for j in rows):return True
        if b:
            for name in X:
                a=frozenset(i for i in grp if name in occ[i])
                if a and grp-a and doable(a,rows,b-1) and doable(grp-a,rows,b-1):return True
        return False
    @lru_cache(None)
    def block(g,j):
        return all(doable(g,frozenset(i for i in j if x not in occ[i]),f) for x in [None]+X)
    E={}
    for I in V:
        partitions={frozenset(u&I for u in c if u&I) for c in codes}
        E[I]={J for J in V if any(all(block(g,J) for g in parts) for parts in partitions)}
    return E

def wins(E,p):
    if not p:
        alive=set(E)
        while alive:
            rest={i for i in alive if E[i]&alive}
            if rest==alive:return True
            alive=rest
        return False
    # binary powering with explicit sets
    A={i:{i} for i in E};B=E
    def mul(a,b):return {i:set().union(*(b[j] for j in a[i])) for i in a}
    while p:
        if p%2:A=mul(A,B)
        B=mul(B,B);p//=2
    return any(i in a for i,a in A.items())

def brute(d,R,W,X,tests):
    codes=None
    for n in range(1,min(len(R),d["nodes"][-1]["cap"])+1):
        for T in combinations(range(len(R)),n):
            if any(len({R[i].ports[j] for i in T})>v["cap"] for j,v in enumerate(d["nodes"])):continue
            if not any(all(a in R[i].permits for i in T) for a in range(8)):continue
            bits={v for i in T for v in R[i].pins}
            if len(bits)>len(dict(bits)):continue
            if any(min((R[i].cost for i in T if i in A),default=None)!=c for A,b,c in tests):continue
            if not positive(T,tests):continue
            if codes is None:codes=set(named(R,X,d))
            if not codes:return None
            G=row_graph(R,X,T,codes,d["budget"][3])
            if wins(G,d["period"]):return n
    return None

if __name__=="__main__":
    from budget import describe
    inp,ans=[json.loads(Path(p).read_text(encoding="utf8")) for p in sys.argv[1:3]]
    print("communication",json.dumps(describe(inp),sort_keys=True))
    print(verify(inp,ans,"--shortest" in sys.argv))
