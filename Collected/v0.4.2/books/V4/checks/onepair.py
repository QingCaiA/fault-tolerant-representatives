"""Finite examples for Appendix B. Python 3.11+, standard library only.
Names are calculated from each actual candidate suffix, independently of
the syntax check. This is not a compiler for the unbounded problem.
"""
from itertools import combinations, product
from collections import Counter
from functools import lru_cache

TAGS = {"10":"0100", "00":"010", "01":"0010"}
SHAPE = {"10":"cross", "00":"nest", "01":"same-left"}
CODES = ("ZJ","ZI","A","B+","B-","C","D+","D-","G")
OPS = {"reset": ("ZJ","ZI"), "+": ("A","B+","C","D+"),
       "-": ("G","A","B-","C","D-")}


def check(condition, case):
    if not condition:
        raise AssertionError(case)


def width(a):
    return 2+(9*a+1).bit_length()


def head(t,B):
    # None selects the old header for the false positive only.
    return "0"*(4*B-1)+"1" if t is None else "0000"+t+"0"*(4*B-7)+"1"


def encode(t,a,d,blocks):
    B=width(a)
    u=head(t,B)
    for op,i,count in blocks:
        check(1<=i<=a and count>0, "invalid block")
        j=9*a+1 if op=="X" else 9*(i-1)+CODES.index(op)+1
        stem=format(j,"0%db" % (B-2))+"0"
        u+=(stem+"0")*(count-1)+stem+"1"
    return u[::-1]+"0"*d


def parse(w,t,a,d):
    """Read w, ignoring counter values and all length equations."""
    B=width(a)
    tail=head(t,B)[::-1]+"0"*d
    if not w.endswith(tail):
        return None
    payload=w[:-len(tail)]
    if len(payload)%B:
        return None
    blocks=[]
    for s in range(0,len(payload),B):
        cell=payload[s:s+B]
        j=int(cell[2:][::-1],2)
        if cell[1]!="0" or not 1<=j<=9*a+1:
            return None
        if cell[0]=="1":
            blocks.append(j)
        elif not blocks or blocks[-1]!=j:
            return None
    return blocks


def numbered(w,t,a,d,edges,start,finish):
    """Verify one path using unary edge numbers and reversed instructions."""
    blocks=parse(w,t,a,d)
    if blocks is None:
        return False
    at,j=finish,0
    while j<len(blocks):
        first=j
        while j<len(blocks) and blocks[j]==9*a+1:
            j+=1
        count=j-first
        if not 1<=count<=len(edges):
            return False
        left,op,i,right=edges[count-1]
        seq=[9*(i-1)+CODES.index(c)+1 for c in reversed(OPS[op])]
        if right!=at or blocks[j:j+len(seq)]!=seq:
            return False
        at,j=left,j+len(seq)
    return at==start


def ordinary(z):
    return "0"*len(z) if z[0]=="0" else "01"+"0"*(len(z)-2)


def marked(n,left):
    check(2<=left<=n,("bad marker",n,left))
    return "0"*(left-1)+"1"+"0"*(n-left)


@lru_cache(maxsize=32)
def headers(a,old):
    if old:
        return {head(None,width(a))[::-1]:"0"}
    return {head(t,width(a))[::-1]:v for t,v in TAGS.items()}


@lru_cache(maxsize=4096)
def name(z,a,d,old=False):
    n=len(z)
    check(n>=2 and z.endswith("0"),"noncritical")
    if d:
        if n>=d+2 and z.endswith("0"*(d+1)):
            return name(z[:-d],a,0,old)
        if n<=d+1 and z=="0"*n:
            return "0"*(n-1)+"1"
        return "00" if z=="10" else ordinary(z)
    if not old and n==5 and z[1:]=="0000":
        return "010" if z[0]=="1" else "0100"
    B=width(a)
    h=B-1
    starts=headers(a,old)
    if n<4*B or z[-4*B:] not in starts:
        return ordinary(z)
    if n==4*B:
        return starts[z]
    # Scan the original z from left to right, most recent cell first.
    first_size=n%B or B
    if first_size not in (h,B):
        return ordinary(z)
    events=[]
    i=0
    while i<n-4*B:
        size=first_size if i==0 else B
        cell=z[i:i+size][::-1]
        j=int(cell[:B-2],2)
        if cell[B-2]!="0" or not 1<=j<=9*a+1:
            return ordinary(z)
        who,k=divmod(j-1,9)
        op="X" if who==a else CODES[k]
        if i==0:
            current,target=op,who
            if size==B and cell[-1]!="1":
                return ordinary(z)
            if size==h and op!="G":
                return ordinary(z)
        elif cell[-1]=="1":
            events.append((n-i,who,op))
        i+=size
    events.append((4*B,-1,"header"))
    p=events[0][0]
    J=next((m for m,c,o in events if c==target and o in ("ZJ","B+","B-")),2*B)
    I=next((m for m,c,o in events if c==target and o in ("ZI","D+","D-")),4*B)
    if current=="G":
        if not 2*B<=J<I<=p:
            return ordinary(z)
        if first_size==h:
            return marked(n,n-J-h+1) if n>=J+h+2 else ordinary(z)
        return marked(n-J+h,n-I+1)
    lengths={"ZJ":p,"ZI":p,"X":p,"A":J,"B+":J+B,"B-":J,
             "C":events[2][0] if len(events)>=3 else 0,"D+":I,"D-":I+B}
    delta=lengths[current]
    return "0"*(n-delta) if 0<delta<n else ordinary(z)


def yb(y):
    return y.startswith("1") and not y.endswith("01")


def f(x):
    if x in ("","0"):
        return "" if not x else "1"
    return "0"+x[1:]+"1" if x[0]=="1" else "1"+x[1:]


def inv(y):
    short={"":"", "0":"0", "00":"1", "01":"11"}
    if y in short:
        return short[y]
    u=y[3:]
    return {"000":"0"+u+"1","001":"10"+u,"010":"110"+u,"011":"111"+u+"01"}[y[:3]]


def mult(x,y,a,d,old):
    if x.startswith("0") and not y:
        return "0"
    last=y.rfind("1")
    if y.startswith("1") and last>0:
        z=y[1:last]
        if x=="0"+z or (x.startswith("10") and last<len(y)-1 and
                         not (len(z)>=2 and z.endswith("0"))):
            return z
    xc=len(x)>=2 and x[0]==x[-1]=="0"
    if xc and y.startswith("0"):
        hits=[z for z in ("0"+x[1:],"1"+x[1:]) if y==name(z,a,d,old)]
        check(len(hits)<2,"ambiguous production")
        if hits:
            return hits[0]
    xb=x.startswith("11") and yb(x[2:])
    if (xb and x=="11"+y) or (not xc and not xb and not yb(y)):
        return f(x)
    return (x if len(x)>=len(y) else y)+"1"


def inspect(w,a,d,old=False):
    rows=[("0"+w,"","0")]
    intervals=[]
    for m in range(2,len(w)+1):
        z=w[-m:]
        y=name(z,a,d,old)
        rows.append(("0"+z[1:],y,z))
        if len(y)+d<m:
            intervals.append((len(y)+d,m))
    for x,y,z in rows:
        check(mult(x,y,a,d,old)==z, ("product",x,y,z))
    for col in (0,2):
        check(len({r[col] for r in rows})==len(w),"left or product repeated")
    repeats=[word for word,c in Counter(r[1] for r in rows).items() if c>1]
    overlaps=[]
    for (x,i),(y,j) in combinations(intervals,2):
        if max(x,y)<i:
            overlaps.append(("cross" if x<y else "nest" if x>y else "same-left",
                             i-max(x,y)))
    if not repeats and not old:
        # Verify the displaced rows in the same product, including the empty name.
        displaced=set()
        for k in range(1,len(w)+1):
            v=inv(rows[0 if k==len(w) else k][1])
            check(v not in displaced and mult(v,"1"+w[-k:]+"1",a,d,old)==f(v),
                  ("swap",k))
            displaced.add(v)
    return intervals,repeats,overlaps


def main():
    # The old one-edge filter needs no X suffix.
    illegal=list(zip(OPS["-"], [1]*5, [1,2,2,5,5]))
    w=encode(None,1,0,illegal)
    check(len(w)==114 and parse(w,None,1,0)==[8,6,5,3,9],"old filter")
    iv,dup,ov=inspect(w,1,0,True)
    check(iv==[(1,24),(23,30),(30,42),(42,54),(54,84),(84,114)] and
          not dup and ov==[("cross",1)],"old false positive")
    print("Old control path at zero: 114 bits, 1 overlapping pair, 0 repeated names.")
    plans=[
        ((), [], "good"),
        (OPS["reset"], [4,8], "good"),
        (OPS["+"], [2,3,4,4], "good"),
        (OPS["-"], [1,2,2,5,5], "over"),
        (OPS["-"], [2,2,2,6,5], "dup"),
        (OPS["+"], [2,3,4,3], "both"),
        (OPS["+"], [2,3,4,5], "dup"),
        (OPS["+"]+OPS["-"], [2,3,4,4,9,9,9,26,18], "good"),
        (OPS["+"]+OPS["-"], [2,3,4,4,10,9,9,27,18], "good")]
    cases=Counter()
    for tag in TAGS:
        for a,d in ((1,0),(1,1),(1,7),(3,2)):
            for cmds,ns,expect in plans:
                word=encode(tag,a,d,list(zip(cmds,[a]*len(cmds),ns)))
                sequence=[9*(a-1)+CODES.index(c)+1 for c in reversed(cmds)]
                check(parse(word,tag,a,d)==sequence,"path syntax")
                iv,dup,ov=inspect(word,a,d)
                check(ov and ov[0]==(SHAPE[tag],1),"initial pair")
                result=("both" if dup else "over") if len(ov)>1 else "dup" if dup else "good"
                check(expect==result,(tag,a,d,ns,expect,result))
                if expect=="over":
                    check(len(ov)==2 and not dup,("budget alone rejects",ns,ov,dup))
                if expect=="both":
                    check(len(ov)==2 and dup==["0"*(12*width(a))],"two failures")
                if expect=="dup":
                    check(len(dup)==1,"one repeated name")
                if d:
                    iv0,dup0,ov0=inspect(word[:-d],a,0)
                    check(([(q+d,m+d) for q,m in iv0],dup0,ov0)==(iv,dup,ov),
                          "threshold translation")
                cases[result]+=1
    print("Tagged words:",dict(cases))
    short=0
    for a,d in ((1,0),(1,1),(1,7),(3,2)):
        for n in range(2,12):
            for bits in product("01",repeat=n-2):
                v="".join(bits)+"0"
                y0,y1=[name(c+v,a,d) for c in "01"]
                check(y0!=y1,"siblings")
                check(all(y.startswith("0") and len(y)<=n and y.count("1")<=1
                          for y in (y0,y1)),"name")
                short+=1
    print("Short sibling pairs checked:",short)
    edges=[(0,"reset",1,1)]
    bad=0
    for tag in TAGS:
        code=encode(tag,1,0,[("ZJ",1,4),("ZI",1,8),("X",1,16)])
        check(numbered(code,tag,1,0,edges,0,1),"numbered reset")
        check(not numbered(code,tag,1,0,edges,1,0),"reversed controls")
        _,dup,ov=inspect(code,1,0)
        check(not dup and len(ov)==1,"numbered image")
        check(numbered(head(tag,6)[::-1],tag,1,0,edges,0,0),"empty run")
        for i in range(len(code)):
            flipped=code[:i]+("1" if code[i]=="0" else "0")+code[i+1:]
            for s in (flipped,code[:i],code[i+1:]):
                check(not numbered(s,tag,1,0,edges,0,1),"damaged filter word")
                bad+=1
    print("Numbered reset words: 3. Rejected bit flips and proper truncations:",bad)
    print("All finite checks passed.")


if __name__=="__main__":
    main()
