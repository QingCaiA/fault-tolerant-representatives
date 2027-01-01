"""Section 4. Compute the least accepted exponent using the explicit DFAs."""
from qbf_filter import compile_qbf,truth
from witness import filter_for,solve
def check(cond):
    if not cond: raise ValueError("filter example")
for rings,goal in [([3,5,7],12),([5,7,11,13,17],120),([3,5,7,11,13,17,23,29,47],212520)]:
    A=filter_for(rings,0)
    r,_=solve(A)
    check(r==goal)
    print(len(A.z),'states, first success',r)
for prefix in ('AE','EA'):
    formula=[[1,-2],[-1,2]]
    A,r=compile_qbf(prefix,formula)
    answer,_=solve(A)
    check(len(A.z)==68643 and r==1027 and answer==(r if truth(prefix,formula) else None))
    print(prefix, len(A.z),'states, first success',answer)
