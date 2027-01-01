"""开局加强的有限核对。仅需标准库。"""
from fractions import Fraction as Q
from itertools import product
from math import prod, comb

def verify23():
    if not __debug__:
        raise RuntimeError("请启用断言")
    A=(24,59,59)
    B=(Q(29,3),Q(21),Q(21))
    D=(32,Q(182,3),Q(182,3))
    def M(x):
        return prod(x)*(1+sum(b/a for a,b in zip(x,B)))
    p=Q(comb(29,14)+15*comb(29,13),comb(44,14))
    L=p*M(D)/M(A)
    t10,t0,_=[prod(A)*b/a/M(A) for a,b in zip(A,B)]
    original = [t10,t0,(1-t10)*Q(10,24)+t10*Q(15,29),
                (1-t10)*Q(10,24)+t10*Q(10,29),
                (1-t10)*Q(4,24)+t10*Q(4,29),
                (1-t0)*Q(8,59)+t0*Q(12,63),
                (1-t0)*Q(3,59)+t0*Q(3,63),
                (1-t0)*Q(15,59)+t0*Q(16,63),
                (1-t10)*Q(5,24)+t10*Q(6,29)]
    limits=[(1800,1930),(1570,1710),(4280,4420),(3950,4090),
            (1500,1640),(1330,1467),(380,510),(2446,2575),(1970,2110)]
    box=[(Q(x,10000),Q(y,10000)) for x,y in limits]
    for (lo,hi),v in zip(box,original):
        assert lo<=(v-L)/(1-L)<=v/(1-L)<=hi
    pools=("014","015","016","017","024","034")
    for t1,t,a,b,g,h,s,c,r in product(*box):
        w=(1-h-s)/6
        nu=(1+w)/3
        q=(1+h-t)/3-c
        alpha=h-q
        d0=d2=(alpha+s)/2
        x5=nu-c
        y2=(d2+3*w-nu)/2
        x6=2*w-y2-nu+r
        x7=q+4*w-nu-x5-x6
        assert 0<=q<=h and 0<=2*t-alpha<=1-2*c-q
        assert 2*c-alpha>=t1 and 3*c<=1
        rows={"0":d0,"123":q,"4567":d2,"14":w}
        for j,x in zip("567",(x5,x6,x7)):
            rows["0"+j]=x
            rows["123"+j]=w-x
        for i in "23":
            rows["0"+i]=y2
            rows[i+"4567"]=w-y2
        assert sum(rows.values())==1 and min(rows.values())>=0
        for label in "01234567":
            assert sum(v for key,v in rows.items() if label in key)==nu
        assert sum(v for key,v in rows.items() if "0" in key and "5" not in key)==c
        for key in rows:
            count=[len(set(key)&set(pool)) for pool in pools]
            assert min(count)==1 and max(count)<=2
            assert count.count(2)==int(key not in ("0","123","4567"))
        assert sum(v for key,v in rows.items() if "2" in key and "6" not in key)==r
        assert g<=2*r and 4*r<=1
        v1,v2=a-t1,b
        z1,z2=(1+v1)/3-c,(1+v2)/3-c
        assert 0<=z1<=v1 and 0<=z2<=v2
        assert z1+z2<=1-2*c and v1-z1+v2-z2<=2*c-t1
    print("九参数区间、512个顶点、非首池同时取舍与各项容量通过。主体≤23，合并≤34。")

if __name__=="__main__":
    verify23()
