"""Raw inputs. Options [state,weight,price,blocked prefixes].
Internal rules [left state,right state,result state,extra blocked prefixes]."""
from itertools import combinations
from pathlib import Path
import json

def base(rows,h,n=3,k=0,budget=(2,2,1,0,1),period=0):
    left,right=[sorted({r[j] for r in rows}) for j in [0,1]]
    def leaf(vals,station):
        return dict(cap=h,see=station,leaf=[[s,"1","0",[]] for s in vals])
    nodes=[leaf(left,"L"),leaf(right,"R")]
    nodes.append(dict(cap=h,children=[0,1],rules=[[l,r,l+"/"+r,[]] for l in left for r in right]))
    opts=[];rules=[];occ={}
    for i,(l,r,w,c,a) in enumerate(rows):
        s=str(i)
        opts.append([s,"1",str(c),sorted(set(range(8))-set(a))])
        rules.append([l+"/"+r,s,s,[]])
        occ[s]=sorted(w)
    nodes.extend([dict(cap=h,see="",leaf=opts),dict(cap=h,children=[2,3],rules=rules)])
    return dict(n=n,copies=k,budget=list(budget),period=period,nodes=nodes,occ=occ)

def five(y=False,bad=False,n=3):
    return base([("u","0","a",1,[0,1]),("v","0","b",1,[0,2]),
                 ("w","1","c",1,[1,2] if bad else [0,3]),("x","0","a",4,[4,5]),
                 ("x" if y else "w","0","b",4,[6,7])],3,n)

def nine(k=0,bad=False,period=0,n=None,release=False):
    names=[{f"s{i}"} for i in range(8)]
    for i,j in combinations(range(8),2):
        if i//4==j//4 or i%4==j%4:
            for v in [i,j]:names[v].add(f"e{i}{j}")
    a=[{0,1,5,6},{0,2,4,6},({1,2} if bad else {0,3})|{4,5}]
    allow=[a[2],a[0],a[1]]+[set(range(8))]*5+[a[2] if release else {4,5}]
    data=base([(x,y,names[i%8],1,allow[i]) for i,(x,y) in
               enumerate(zip("xxyzxyyzy","011001010"))],8,n or 3+k,k,(2,2,1,0,2),period)
    data["nodes"][0]["cap"]=3
    data["nodes"][1]["cap"]=2
    return data

def examples():
    yield "fiveX",five()
    yield "fiveY",five(True)
    yield "fiveMinus",five(bad=True)
    for j,name in [(2,"K2"),(3,"read1")]:
        t=five(True);t["budget"][j]+=1
        yield "fiveY"+name,t
    yield "fiveYMinus",five(True,True)
    for bad in (False,True):
        t=base([("x","0","a",1,[0]),("y","0","b",1,[0]),("z","0","c",1,[0])],
               3,n=4,budget=(3,1,2,0,0))
        t["nodes"][3]["leaf"].insert(0,["0","1","1",list(range(1,8))])
        t["nodes"][3]["pin"]=[3,"0011" if bad else "0111"]
        yield "pinBad" if bad else "pinGood",t
    yield "nine",nine()
    yield "nineBoth",nine(release=True)
    yield "large",nine(64,n=1024,period=2**80+2)
    yield "largeOdd",nine(64,n=1024,period=2**80+1)
    yield "largeMinus",nine(64,True,n=1024)
    t=five()
    t["nodes"][3]["leaf"].insert(0,["0","91/2","-13",list(range(8))])
    yield "filter",t
    yield "ties",dict(n=3,copies=0,budget=[3,1,1,0,0],period=0,
         nodes=[dict(cap=2,see="L",leaf=[["q","1/3",p,[]] for p in ("2/3","-2","-2")])],occ={"q":[]})
    for h in (3,4):
        # The cheap A shares both observations with B. Execution needs expensive A too.
        t=base([("x","0","a",1,[0,1]),("x","0","b",1,[0,2]),
                ("y","0","a",2,[0,1]),("z","0","c",1,[0,3])],h,budget=(3,1,1,0,1))
        t["nodes"][-1]["rules"][2][2]="0"
        yield "split"+str(h),t
    # Two local projections, different leaf prices. No common cheap pair at capacity one.
    for cap in (1,2):
        t=base([("x","0","a",1,[0]),("y","0","a",2,[0]),
                ("x","0","b",2,[0]),("y","0","b",1,[0]),
                ("x","0","c",1,[0]),("y","0","c",1,[0])],3,budget=(2,1,3,0,1))
        for i,row in enumerate(t["nodes"][-1]["rules"]):row[2]=str(i//2*2)
        t["nodes"][0]["cap"]=cap
        yield "price"+str(cap),t

if __name__=="__main__":
    root=Path(__file__).resolve().parent/"inputs"
    root.mkdir(exist_ok=True)
    for name,d in examples():
        (root/(name+".json")).write_text(json.dumps(d,ensure_ascii=False,indent=2)+"\n",encoding="utf8")
