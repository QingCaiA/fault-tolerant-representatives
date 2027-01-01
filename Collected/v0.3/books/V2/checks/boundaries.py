"""Two small examples from the comparison and outlook sections. Python 3.11."""
import itertools as it
from collections import defaultdict

if not __debug__:
    raise SystemExit("Use Python with assertions enabled.")

# Extra worker a takes a regular slot. Worker i can move to s, encoded by 3.
M=[w for w in it.permutations(range(4)) if w[3]!=3 and all(w[i] in (i,3) for i in range(3))]
assert len(M)==3
for i in range(3):
    answers=[w for w in M if w[i]!=i]
    assert len(answers)==1 and answers[0][3]==i and answers[0][i]==3
for i in range(4):
    for j in set(w[i] for w in M):
        assert any(w[i]!=j for w in M)
print("Buying edges: 3 perfect matchings. Each is forced by its own failure.")

capacity=(2,2,3,3,3)
slots=tuple(i for i,c in enumerate(capacity) for _ in range(c))
names=range(len(slots))
def load(w):
    return tuple(sum(slots[x]==i for x in w) for i in range(len(capacity)))
groups=defaultdict(list)
for row in it.permutations(names,3): groups[load(row)].append(row)
assert set(groups)=={x for x in it.product(*(range(c+1) for c in capacity)) if sum(x)==3}
assert len(groups)==33
table={}
for x,rows in groups.items():
    a=rows[0]
    b=next(w for w in rows if w[0]!=a[0])
    table[x]=[a,b]
    # The demand x fixes this vector exactly. Every single name is avoidable.
    assert all(any(w[0]!=f for w in table[x]) for f in names)
tests=success=0
for t in range(4):
    for units in it.combinations_with_replacement(range(10),t):
        p=[units.count(i) for i in range(5)]
        r=[units.count(i+5) for i in range(5)]
        if any(p[i]+r[i]>c for i,c in enumerate(capacity)):continue
        allowed=[x for x in groups if all(r[i]<=x[i]<=c-p[i] for i,c in enumerate(capacity))]
        for f in [-1,*names]:
            test=lambda W:any(w[0]!=f for x in allowed for w in W[x])
            assert test(groups)==test(table)
            tests+=1
            success+=test(groups)
print("Pressure 3: full graph with 13 distinct names, original rows",
      sum(map(len,groups.values())), "vectors",len(groups),"stored",sum(map(len,table.values())))
print("Admissible tests including failures:", tests, "feasible:",success)
