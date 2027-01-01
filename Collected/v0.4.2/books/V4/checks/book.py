"""Check the worked examples against the paper's two separate implementations."""
from pathlib import Path
import sys,itertools,collections,json
import direct,witness,index
from fractions import Fraction
w='10001010'
ok,edges=witness.inspect(w)
assert ok and len(edges)==8
T=direct.Shape.parse(w)
assert T.read(1,'0000')==('00001010','0000',w)
assert T.read(0,'')==T.read(1,'01')==T.read(2,'011')==('','01','011')
for e in edges:
    assert direct.product(*e[:2])==e[2]
    for c,v in enumerate(e):assert T.read(c,v)==e
assert witness.solve(witness.filter_for([3,5,7],0))[0]==12
counts=[]
for n in range(1,15):
    count=0
    for bits in itertools.product('01',repeat=n-1):
        a=''.join(bits)+'0'
        ok1,tab=witness.inspect(a)
        ok2=len(set(row[1] for row in tab))==n
        try:shape=direct.Shape.parse(a)
        except direct.Impossible: shape=None
        assert ok1==ok2==(shape is not None)
        count+=ok1
    assert count==index.words(n)
    counts.append(count)
n=256
c=index.counts(n)
R=1+sum(m*max(h,(h*(h+1)+7)//8) for h,m in c.items())
A=index.Raw(n,3)
assert R==257 and A.D==65
seen=set()
worst=0
for a,h in index.codes(n):
    shape=direct.Shape(n,a,h)
    word=shape.suffix(n)
    state=A.encode(word)
    probes=[]
    def ask(i):
        assert 1<=i<=n
        probes.append(i)
        return int(word[-i])
    assert A.read(state,ask,1,'')==('0'+word,'','0')
    assert len(probes)<=3
    worst=max(worst,len(probes))
    seen.add(state)
assert len(seen)==65
print(json.dumps(dict(seed=w,edges=edges,success_by_length=counts,
    ending_in_zero_tested=2**14-1,first_r=12,states_in_use=len(seen),
    n_256_words=index.words(n),chain_counts=c,slots=R,worst_probes=worst),indent=2))
