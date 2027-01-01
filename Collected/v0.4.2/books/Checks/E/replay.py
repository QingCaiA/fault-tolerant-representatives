"""One deterministic local replay. All files are read-only unless --write is supplied."""
from itertools import product,combinations
from collections import Counter
from fractions import Fraction
from pathlib import Path
import sys,json,copy
import cases,solve,check,tree
from deploy import Deployment
from reader import Seed,op
if not __debug__:raise RuntimeError("assertions required")
HERE=Path(__file__).resolve().parent
WRITE="--write" in sys.argv
def save(p,o):
    if WRITE:p.write_text(json.dumps(o,ensure_ascii=False,indent=1)+"\n","utf8")
    assert json.loads(p.read_text("utf8"))==json.loads(json.dumps(o)),p

def protocol(d,c):
    obj=Deployment(d,c)
    slots={0,1%obj.period,obj.period-1,obj.period//2}
    inject=advance=count=0
    for h in sorted(slots):
        for i,row in enumerate(obj.rows):
            for b in sorted({0,(1<<obj.k)-1,((1<<obj.k)-1)//3}):
                key=obj.write(h,(i,b))
                assert obj.archive(h,key,lambda x:x in row.names)==(i,b)
                inject+=1
        e=obj.days[obj.phase(h)]
        for w,i in e["rep"]:
            row=obj.rows[i]
            for x in [None]+obj.X:
                j,b=obj.next(h,obj.write(h,(i,0)),x,lambda y:y in row.names)
                assert j in obj.supp and not b and x not in obj.rows[j].names
                assert not set(obj.rows[j].names)&set(row.names)
                advance+=1
    for i in [None]+list(range(len(obj.rows))):
        for x in [None]+obj.X:
            m,p,u=obj.ledger_entry(None if i is None else (i,0),x)
            if m:assert obj.rows[u[0]].cost==p
            else:assert u is p is None
            count+=1
    a=obj.seed.p
    for i in obj.supp:
        assert obj.physical((i,0),"D"+a)==(False,False)
        assert obj.physical((i,0),"O"+a)==(True,True)
    if obj.k:assert obj.physical((obj.supp[0],1),"D"+a)==(True,False)
    return dict(injections=inject,steps=advance,base_histories=count)

def fixtures():
    out={}
    for name,d in cases.examples():
        save(HERE/"inputs"/(name+".json"),d)
        c,stat,g=solve.solve(d)
        c=json.loads(json.dumps(c))
        save(HERE/"answers"/(name+".json"),c)
        result=check.verify(d,c,True)
        out[name]=dict(result=result,graphs=g,stats=stat)
        if c["ok"]:out[name]["runtime"]=protocol(d,c)
        if name in ["fiveX","fiveY"]:
            R=check.original(d);W,X,T=check.setup(d,R)
            codes=list(check.named(R,X,d));a=set(g[0][0])
            assert len(codes)==8 and sum(all(len(h&a)<=1 for h in u) for u in codes)==(4 if name=="fiveX" else 0)
            assert g[0][1:]==([4,4,1,None] if name=="fiveX" else [4,2,None,2])
        if name in ("nine","large","largeOdd"):assert g[0][1:4]==[231,296,2]
        if name=="nineBoth":assert len(list(tree.Problem(d).tables()))==2
        if name=="split4":assert len(c["support"])==4
    return out

def tiny():
    # Exhaust the 2 by 2 product with each cell absent or one of three singletons.
    # Second panel has empty occupancy, intersections and position-dependent physical bans.
    configurations=[("L","R",[2,2,1,0,1],0),("L","R",[2,1,2,0,1],1),
        ("L","L",[2,1,2,1,1],2),("LR","R",[2,2,1,0,0],3),
        ("","",[1,1,2,1,2],0),("R","LR",[2,1,2,0,1],1)]
    out=[]
    for panel in range(2):
        for u,v,budget,period in configurations:
            count=Counter();merged=0
            for labels in product(range(4),repeat=4):
                options=lambda see:dict(cap=2,see=see,leaf=[["0","2/3","-1/2",[]],["1","3/5","1/4",[]]])
                rules=[[str(i//2),str(i%2),str(t),([] if not panel else [[1],[2],[0],[0,2]][i])]
                       for i,t in enumerate(labels) if t]
                occ={"1":["a"],"2":["b"],"3":["c"]} if not panel else {"1":[],"2":["a","b"],"3":["b"]}
                d=dict(n=3,copies=0,budget=budget,period=period,occ=occ,
                       nodes=[options(u),options(v),dict(cap=4,children=[0,1],rules=rules)])
                ans,stats,_=solve.solve(d)
                check.verify(d,ans,True)
                count[len(ans.get("support",[]))]+=1
                merged+=stats["attempts"]>stats["retained"]
                tree.Node.batch.cache_clear()
            out.append([panel,u,v,budget,period,dict(sorted(count.items())),merged])
    return out

def attack():
    d=cases.five()
    c=json.loads(json.dumps(solve.solve(d)[0]));e=c["sequence"][-1]
    def mutate(key,value):
        a=copy.deepcopy(c);t=a
        for k in key[:-1]:t=t[k]
        t[key[-1]]=value
        return a
    i=next(i for i,k in enumerate(e["keys"]) if i and k[1]==e["keys"][0][1])
    b=["sequence",0]
    tests=[{"ok":False},mutate(["weights",0],"0"),mutate(["weights",1],"4"),
           mutate(["support",1],c["support"][0]),mutate(["winners",0],None),
           mutate(["centre"],"111"),mutate(["patterns"],["111"]),
           mutate(["open",0],10),mutate(["period"],3),
           mutate(b+["keys",i,1],1-e["keys"][i][1]),mutate(b+["keys",0,2],2),
           mutate(b+["rep",0,1],e["rep"][1][1]),
           mutate(b+["fast",0,1,0],[0,0,1]),mutate(b+["slow",0,1],100),
           mutate(b+["src"],0),mutate(b+["dst"],3),mutate(["originals",0],[99])]
    for i,a in enumerate(tests):
        try:check.verify(d,a)
        except (ValueError,IndexError,KeyError):continue
        raise AssertionError(("accepted",i))
    return len(tests)

def physical():
    results=[]
    for n in [3,4,8,64,1024]:
        for func in (cases.five,lambda bad,n:cases.nine(bad=bad,n=n)):
            rows=[check.original(func(bad=b,n=n)) for b in (False,True)]
            for k in (1,2):
                sigs=[[len(frozenset.intersection(*(r.permits for r in part))) for part in combinations(R,k)] for R in rows]
                assert sigs[0]==sigs[1]
            c=solve.solve(func(bad=False,n=n))[0]
            reader=Seed(n,c["patterns"])
            assert reader.count==1<<(n-3) and reader.p=="0"*n
            nums=range(1<<n) if n<=8 else [0,1,2**(n-3)-1,2**(n-3),2**n-1]
            for j in nums:
                p=format(j,f"0{n}b")
                for x in ["O"+p]+(["D"+p] if not p.startswith("000") else []):
                    e=x,"HW"+x+"#","W"+x
                    assert op(*e[:2])==e[2] and all(reader.read(i,w)==e for i,w in enumerate(e))
                e=("A"+p,"B"+p,"Z"+p) if j else ("D"+p,"E"+p,"Z"+p)
                assert op(*e[:2])==e[2] and all(reader.read(i,w)==e for i,w in enumerate(e))
            results.append([len(rows[0]),n,len(nums)])
    return results

def weights():
    # Separate strict feasibility tests, including rank defects and forced zero.
    n=0
    for a,b in product(range(8),repeat=2):
        A=[[1]*3]+[[int(x>>j&1) for j in range(3)] for x in [a,b]]
        for i,j in product(range(4),repeat=2):
            y=list(map(Fraction,[3,i,j]))
            solution=tree.strict(A,y)
            tests=[({h for h,x in enumerate(t) if x},u,None) for t,u in zip(A,y)]
            assert (solution is not None)==check.positive(range(3),tests)
            if solution:
                assert min(solution)>0 and all(sum(u*v for u,v in zip(t,solution))==c for t,c in zip(A,y))
            n+=1
    return n

if __name__=="__main__":
    results=dict(fixtures=fixtures(),tiny=tiny(),rejections=attack(),addresses=physical(),systems=weights())
    save(HERE/"results.json",results)
    print("PASS",len(results["fixtures"]),"fixtures,",256*len(results["tiny"]),"tiny,",results["rejections"],"tamper,",results["systems"],"rational systems")
