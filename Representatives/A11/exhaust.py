"""Independent graph enumeration for the four- and six-point cases. 1 means allowed."""
from itertools import permutations,combinations,product
from collections import Counter
from pathlib import Path
import sys,json

def allgraphs(n):
    E=list(combinations(range(n),2))
    index={e:1<<i for i,e in enumerate(E)}
    def edge(x,y):return index[min(x,y),max(x,y)]
    rules=set((edge(x,y)|edge(y,z)|edge(z,w),edge(w,x)) for x,y,z,w in permutations(range(n),4))
    graphs=[g for g in range(1<<len(E)) if all(g&a or not g&b for a,b in rules)]
    return graphs,edge,E

def four():
    G,e,E=allgraphs(4)
    result=[]
    for x,y in product(G,repeat=2):
        if x&e(0,1) or not y&e(2,3):continue
        if not all(x&(e(0,p)|e(1,p)) for p in (2,3)):continue
        if any(x&e(a,b) and y&e(c,d) for a,b,c,d in permutations(range(4))):continue
        for tail in product((0,1),repeat=3):
            s=[0,*tail]
            i=1^s[1]
            j=s[2]^s[3]
            if all(not g&e(a,b) or (s[a]^s[b])==k for g,k in ((x,i),(y,j)) for a,b in E):
                result.append([x,y,''.join(map(str,s)),i,j])
                break
        else:raise RuntimeError('no parity certificate for a locked pair')
    assert len(result)==7
    return dict(closed=len(G),cases=result)

def six():
    G,e,E=allgraphs(6)
    splits=[tuple(e(x,y) for x,y in zip(p[::2],p[1::2])) for p in permutations(range(6))
            if all(x<y for x,y in zip(p[::2],p[1::2]))]
    def mask(g,k):return sum(1<<j for j,v in enumerate(splits) if g&v[k])
    # For a fixed first graph, exclude a second or third graph only when
    # a redistribution leaving the remaining original good pair intact works.
    Y=[(g,mask(g,1)) for g in G if g&e(2,3)]
    Z=[(g,mask(g,2)) for g in G if g&e(4,5)]
    fixedY=sum(1<<j for j,v in enumerate(splits) if v[1]==e(2,3))
    fixedZ=sum(1<<j for j,v in enumerate(splits) if v[2]==e(4,5))
    count=0
    before=0
    after=0
    records=[]
    for x in G:
        if x&e(0,1) or not all(x&(e(0,p)|e(1,p)) for p in range(2,6)):continue
        a=mask(x,0)
        count+=1
        yy=[(y,b) for y,b in Y if not a&b&fixedZ]
        zz=[(z,c) for z,c in Z if not a&c&fixedY]
        before+=len(Y)*len(Z)
        after+=len(yy)*len(zz)
        for (y,b),(z,c) in product(yy,zz):
            if a&b&c:continue
            for tail in product((0,1),repeat=5):
                s=[0,*tail]
                modes=[1^s[1],s[2]^s[3],s[4]^s[5]]
                if all(bool(g&e(r,t))==((s[r]^s[t])==h) for g,h in zip([x,y,z],modes) for r,t in E):
                    assert not modes[0] or s==[0,0,1,1,1,1]
                    assert not modes[1] or s[1]==1 and s[2]!=s[3]
                    assert not modes[2] or s[1]==1 and s[4]!=s[5]
                    records.append([x,y,z,''.join(map(str,s)),*modes])
                    break
            else:raise RuntimeError('no common exact cut')
    assert len(records)==17
    return dict(closed=len(G),eligible=[count,len(Y),len(Z)],before=before,after=after,cases=records)

def record(name,obj):
    path=Path(__file__).with_name(name)
    if '--write' in sys.argv:path.write_text(json.dumps(obj,ensure_ascii=False,indent=2)+'\n',encoding='utf8')
    else:assert json.loads(path.read_text('utf8'))==obj
    print('PASS',name)

if __name__=='__main__':
    result=dict(four=four(),six=six())
    print(result['four'])
    print({k:v for k,v in result['six'].items() if k!='cases'})
    record('graphs.json',result)
