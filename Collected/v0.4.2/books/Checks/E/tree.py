"""Exact bottom-up convolution and anchored tuple DP."""
from collections import Counter,defaultdict
from itertools import product,combinations,combinations_with_replacement
from fractions import Fraction as Q
from functools import cache,reduce
from operator import or_

def mask(bits):
    if not all(type(i)==int and 0<=i<8 for i in bits):raise ValueError("prefix")
    return sum(1<<i for i in set(bits))

def index(seq):
    d={}
    return tuple(d.setdefault(x,len(d)) for x in seq)

def combine(x,y):return tuple(a+b for a,b in zip(x,y))

def strict(A,b):
    n=len(A[0]);x=[Q(0)]*n;count=0
    for r in range(min(len(A),n),0,-1):
        for J in combinations(range(n),r):
            a=[[Q(row[j]) for j in J]+[c] for row,c in zip(A,b)]
            for j in range(r):
                i=next((s for s in range(j,len(a)) if a[s][j]),None)
                if i is None:break
                a[i],a[j]=a[j],a[i]
                v=a[j][j];a[j]=[u/v for u in a[j]]
                for s in range(len(a)):
                    if s!=j and a[s][j]:
                        v=a[s][j];a[s]=[u-v*t for u,t in zip(a[s],a[j])]
            else:
                if any(row[-1] for row in a[r:]) or any(row[-1]<0 for row in a[:r]):continue
                count+=1
                for j,i in enumerate(J):x[i]+=a[j][-1]
                if all(x):return [u/count for u in x]
    return None

def quotient(cells):
    coords=[sorted({p[t] for p in cells}) for t in range(2)]
    sig={p:tuple(sorted(C.items())) for p,C in cells.items()}
    labels=[]
    for t in range(2):
        vectors=[tuple(sig.get((a,b) if t==0 else (b,a),()) for b in coords[1-t]) for a in coords[t]]
        labels.append(dict(zip(coords[t],index(vectors))))
    out={}
    for (a,b),C in cells.items():
        if out.setdefault((labels[0][a],labels[1][b]),C)!=C:raise ArithmeticError("not constant")
    return labels,out

class Node:
    def __init__(self,node,prev,stat):
        self.stat=stat
        self.cap=node["cap"];self.pre=defaultdict(list)
        self.mass=Counter();self.lo={};self.example={}
        cells=defaultdict(Counter)
        def record(q,pre,a,c,w):
            self.pre[q].append(pre);self.mass[q]+=a
            if q not in self.lo or c<self.lo[q]:
                self.lo[q]=c;self.example[q]=w
        if "leaf" in node:
            self.sons=None;self.option=[]
            self.pins=node.get("pin",[None,"*"*len(node["leaf"])])[1]
            for i,(s,a,c,f) in enumerate(node["leaf"]):
                if Q(a)<=0:raise ValueError("nonpositive original")
                q=(s,mask(f))
                w=((i,),)+tuple((i,) if z in node["see"] else () for z in "LR")
                self.option.append((w,Q(c)))
                record(q,i,Q(a),Q(c),w)
                cells[w[1:]][q]+=1
            self.types,self.count=quotient(cells)
        else:
            l,r=self.sons=[prev[i] for i in node["children"]]
            rule={(x,y):(s,mask(f)) for x,y,s,f in node["rules"]}
            if len(rule)!=len(node["rules"]):raise ValueError("nondeterministic")
            delta={}
            for x,y in product(l.mass,r.mass):
                if (x[0],y[0]) not in rule:continue
                z,f=rule[x[0],y[0]]
                q=(z,x[1]|y[1]|f)
                delta[x,y]=q
                record(q,(x,y),l.mass[x]*r.mass[y],l.lo[x]+r.lo[y],
                       combine(l.example[x],r.example[y]))
            for ((i,j),A),((u,v),B) in product(l.count.items(),r.count.items()):
                for x,y in product(A,B):
                    if (x,y) in delta:
                        cells[(i,u),(j,v)][delta[x,y]]+=A[x]*B[y]
            pairs,self.count=quotient(cells)
            self.types=[{a+b:t for (a,i),(b,j) in product(l.types[k].items(),r.types[k].items())
                         if (t:=pairs[k].get((i,j))) is not None} for k in (0,1)]
        self.size=[Counter(d.values()) for d in self.types]
        self.num=Counter()
        for (i,j),C in self.count.items():
            for q,v in C.items():self.num[q]+=v*self.size[0][i]*self.size[1][j]
        stat["widths"].append([len(self.mass),len(self.size[0]),len(self.size[1])])

    def expand(self,q):
        if self.sons is None:
            for i in self.pre[q]:yield self.option[i]
        else:
            l,r=self.sons
            for x,y in self.pre[q]:
                for a,c in l.expand(x):
                    for b,d in r.expand(y):yield combine(a,b),c+d

    @cache
    def batch(self,V):
        tab={}
        def keep(rows,e,B):
            self.stat["attempts"]+=1
            parts=tuple(index(w[j] for w in rows) for j in range(3))
            if len(set(parts[0]))>self.cap:return
            anchors=tuple(tuple(self.types[j][w[j+1]] for w in rows) for j in range(2))
            tab.setdefault((e,B,parts,anchors),rows)
        if self.sons is None:
            for I in product(*(self.pre[q] for q in V)):
                e=tuple(self.option[i][1]==self.lo[q] for i,q in zip(I,V))
                extra=256 if {"0","1"}<={self.pins[i] for i in I} else 0
                keep(tuple(self.option[i][0] for i in I),e,extra|reduce(or_,(q[1] for q in V)))
        else:
            l,r=self.sons
            for P in product(*(self.pre[q] for q in V)):
                X,Y=zip(*P)
                bridge=tuple(l.lo[x]+r.lo[y]==self.lo[q] for x,y,q in zip(X,Y,V))
                local=reduce(or_,(q[1] for q in V))
                for ((a,A,_,_),u),((b,B,_,_),v) in product(l.batch(X).items(),r.batch(Y).items()):
                    e=tuple(i and j and k for i,j,k in zip(a,b,bridge))
                    keep(tuple(combine(x,y) for x,y in zip(u,v)),e,A|B|local)
        self.stat["retained"]+=len(tab)
        return tab

class Problem:
    def __init__(self,d):
        self.d=d
        self.k=d["copies"]
        L,R,K,f,s=d["budget"]
        if min(L,R,K)<1 or min(d["period"],f,s,self.k,d["n"]-3-self.k)<0:raise ValueError("domain")
        self.stats=dict(widths=[],attempts=0,retained=0,static_vectors=0,common_vectors=0)
        nodes=[]
        self.pins=[]
        for v in d["nodes"]:nodes.append(Node(v,nodes,self.stats))
        def positions(v):
            node=d["nodes"][v]
            if "leaf" in node:
                self.pins.append(node.get("pin"))
            else:
                for j in node["children"]:positions(j)
        positions(len(nodes)-1)
        used=set()
        for pin in self.pins:
            if pin:
                j,s=pin
                if j in used or not 3+self.k<=j<d["n"] or set(s)-set("01*"):raise ValueError("pin")
                used.add(j)
        self.root=r=nodes[-1]
        self.W={q:tuple(sorted(set(d["occ"][q[0]]))) for q in r.mass if q[0] in d["occ"] and q[1]!=255}
        self.images=sorted(set(self.W.values()))
        self.names=sorted({z for w in d["occ"].values() for z in w})
        self.ledger=[]
        for y,u in product([()]+self.images,[None]+self.names):
            ok=[q for q,w in self.W.items() if u not in w and not set(y).intersection(w)]
            self.ledger.append((frozenset(ok),sum((r.mass[q] for q in ok),Q(0))*(1<<self.k),
                                min((r.lo[q] for q in ok),default=None)))
        self.raw=sorted((w,q,c) for q in self.W for w,c in r.expand(q))
        if self.k and R<len({w[2] for w,q,c in self.raw}):raise ValueError("copy lemma requires faithful R")
        self.ids={w[0]:i for i,(w,q,c) in enumerate(self.raw)}
        self.img=[self.images.index(self.W[q]) for w,q,c in self.raw]
        if len(self.ids)!=len(self.raw) or len(self.raw)!=sum(r.num[q] for q in self.W):
            raise ArithmeticError("bad decomposition")
        N=defaultdict(Counter)
        for p,C in r.count.items():
            for q,n in C.items():
                if q in self.W:N[p][self.images.index(self.W[q])]+=n
        self.N={p:C for p,C in N.items() if C}
        self.stats["base_menu"]=len(self.raw)
        self.stats["menu"]=len(self.raw)<<self.k

    def tables(self):
        r=self.root
        def col(w):
            q=next(q for q in self.W if self.W[q]==w)
            return tuple(int(q in a) for a,b,c in self.ledger)
        cols=[col(w) for w in self.images]
        n=len(cols)
        b=[s for a,s,c in self.ledger]
        pinned={i for i,C in enumerate(cols) if any(v and all(not D[j] for l,D in enumerate(cols) if l!=i)
                                                  for j,v in enumerate(C))}
        for h in range(max(1,len(pinned)),min(r.cap,len(self.raw),n*n)+1):
            for T in combinations_with_replacement(range(n),h):
                if not pinned.issubset(T) or any(T.count(i)>min(n,self.img.count(i)) for i in set(T)):continue
                A=list(zip(*(cols[i] for i in T)))
                seen={}
                if any(seen.setdefault(row,z)!=z for row,z in zip(A,b)):continue
                weight=strict(A,b)
                if weight is None:continue
                options=[[q for q,w in self.W.items() if w==self.images[i]] for i in T]
                for V in product(*options):
                    if any(V[j]>V[j+1] and T[j]==T[j+1] for j in range(h-1)):continue
                    if any(V.count(q)>r.num[q] for q in set(V)):continue
                    self.stats["static_vectors"]+=1
                    if reduce(or_,(q[1] for q in V))==255:continue
                    self.stats["common_vectors"]+=1
                    for (e,B,parts,anchors),rows in r.batch(V).items():
                        if B>=255 or len(set(parts[0]))!=h:continue
                        win=[]
                        for ok,s,c in self.ledger:
                            i=next((j for j,q in enumerate(V) if q in ok and e[j] and r.lo[q]==c),None)
                            if s and i is None:break
                            win.append(i)
                        else:
                            ids=tuple(self.ids[x[0]] for x in rows)
                            yield ids,weight,win,B
