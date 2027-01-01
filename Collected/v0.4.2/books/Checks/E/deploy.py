"""Public read-only deployment. No stored history. Inputs are checked on installation."""
import json,sys
from pathlib import Path
from check import original,setup,verify,need
from reader import Seed

class Deployment:
    def __init__(self,d,ans):
        need(ans["ok"]);verify(d,ans)
        self.rows=original(d)
        self.W,self.X,self.ledger=setup(d,self.rows)
        self.days=ans["sequence"];self.length=[]
        self.functions={}
        for h,t in enumerate(self.days):
            if type(t)==list:
                self.length.append(sum(self.length[i] for i in t))
            else:
                self.length.append(1)
                self.functions[h]=({r.left:z[0] for r,z in zip(self.rows,t["keys"])},
                                   {r.right:z[1] for r,z in zip(self.rows,t["keys"])})
        self.period=self.length[-1]
        self.first=ans["open"];self.k=d["copies"]
        self.supp=ans["support"];self.winners=ans["winners"];self.R=d["budget"][1]
        self.seed=Seed(d["n"],ans["patterns"])
    def phase(self,h):
        i=len(self.days)-1
        h%=self.period
        while type(self.days[i])==list:
            l,r=self.days[i]
            if h<self.length[l]:i=l
            else:h-=self.length[l];i=r
        return i
    def representative(self,h,w):
        i=dict(self.days[self.phase(h)]["rep"])[w]
        return (i,0)
    def opening(self,ban):
        return self.representative(0,self.first[([None]+self.X).index(ban)])
    def left(self,h,projected):
        return self.functions[self.phase(h)][0][projected]
    def right(self,h,projected,block):
        return self.functions[self.phase(h)][1][projected]+self.R*block
    def private(self,h,delivered):
        return self.days[self.phase(h)]["keys"][delivered[0]][2]
    def write(self,h,delivered):
        i,b=delivered;row=self.rows[i]
        need(0<=b<1<<self.k)
        return self.left(h,row.left),self.right(h,row.right,b),self.private(h,delivered)
    def read(self,t,probe):
        while type(t)!=int:t=t[2 if probe(self.X[t[0]]) else 1]
        return t
    def next(self,h,key,ban,probe):
        # h is the public phase of the preceding night.
        t=self.days[self.phase(h)]
        w=next(a for k,a in t["fast"] if tuple(k)==key)[([None]+self.X).index(ban)]
        return self.representative(h+1,self.read(w,probe))
    def archive(self,h,key,probe):
        l,r,z=key;b,y=divmod(r,self.R)
        t=self.days[self.phase(h)]
        a=next(a for k,a in t["slow"] if tuple(k)==(l,y,z))
        return self.read(a,probe),b
    def ledger_entry(self,yesterday,ban):
        i=0 if yesterday is None else 1+self.W.index(self.rows[yesterday[0]].names)
        j=i*(len(self.X)+1)+([None]+self.X).index(ban)
        t,m,c=self.ledger[j]
        a=self.winners[j]
        return m,c,None if a is None else (self.supp[a],0)
    def physical(self,original_id,x):
        """Is e(x) required by this ID, and is it present in the frozen matching?"""
        i,b=original_id;n=self.seed.n
        p=x[1:];need(len(p)==n and set(p)<=set("01"))
        ok=int(p[:3],2) in self.rows[i].permits and int("0"+p[3:3+self.k],2)==b
        ok=ok and all(p[j]==a for j,a in self.rows[i].pins)
        required=x=="J"+"1"*n or x[0]=="O" or (x[0]=="D" and not ok)
        present=self.seed.read_short(0,x)==((x,0),("HW"+x+"#",0),("W"+x,0))
        return required,present

if __name__=="__main__":
    from budget import describe
    d,ans=[json.loads(Path(x).read_text(encoding="utf8")) for x in sys.argv[1:3]]
    print("communication",json.dumps(describe(d),sort_keys=True))
    run=Deployment(d,ans)
    y=run.opening(None)
    print("period",run.period,"opening",run.rows[y[0]].id,y[1])
    for h in range(4):
        key=run.write(h,y)
        # Only the harness knows the ID. The two readers receive independent probe oracles.
        probe=lambda x:x in run.rows[y[0]].names
        a=run.archive(h,key,probe)
        z=run.next(h,key,None,probe)
        print("night",h,"key",key,"archived",run.rows[a[0]].id,"next",run.rows[z[0]].id)
        y=z
