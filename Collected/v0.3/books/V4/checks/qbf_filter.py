"""Compile a closed prenex CNF into an explicit binary DFA. Small test cases only."""
from witness import DFA, order
from math import prod,isqrt
from collections import deque

def clocks(h):
    seen=set()
    out=[]
    c=3
    while prod(seen)<=2**h:
        if all(c%i for i in range(2,isqrt(c)+1)):
            x=order(c)
            for q in range(3,x+1,2):
                if x%q==0 and q not in seen and all(q%i for i in range(2,isqrt(q)+1)):
                    seen.add(q)
                    out.append((c,q))
                    break
        c+=2
    return out

def truth(quant,cnf):
    def go(i,t):
        if i==len(quant):
            return all(any(t[abs(v)-1]==(v>0) for v in row) for row in cnf)
        return (any if quant[i]=='E' else all)(go(i+1,t+[b]) for b in (False,True))
    return go(0,[])

def compile_qbf(quant,cnf):
    h=len(quant)
    if not h or set(quant)-set('EA') or not cnf or not all(cnf):
        raise ValueError("nonempty prefix and nonempty clauses required")
    if any(not 1<=abs(v)<=h for row in cnf for v in row):
        raise ValueError("literal")
    clocks_used=clocks(h)
    m=len(clocks_used)
    Q=prod(q for c,q in clocks_used)
    M=(m*Q).bit_length()
    # Each entry is a bit lookup and what to do with the result.
    tasks=[(abs(v)-1,'lit',v>0,i==len(row)-1) for row in cnf for i,v in enumerate(row)]
    tasks.extend((i,'up',False,False) for i in reversed(range(h)))
    tasks.append((0,'wake',False,False))  # replaced by a direct wake query at slot start
    tasks=[tasks[-1]]+tasks[:-1]+[(i,'end',False,False) for i in range(h)]
    B=m*m*M
    W=1<<(B*len(tasks)-1).bit_length()
    D=W*(1<<h)
    r0=m+D+1
    vals=[]
    tables=[]
    for c,q in clocks_used:
        vals.append([(x*(Q//q)*pow(Q//q,-1,q))%Q for x in range(q)])
        tables.append({pow(2,j,c)-1:j%q for j in range(order(c))})

    # Control (wake level, root result, matrix result, clause value, selected sibling, last).
    init=(-1,-1,True,False,-1,True)
    def action(ctrl,task,b):
        w,done,v,cl,new,last=ctrl
        i,op,sign,fin=tasks[task]
        if op=='end':
            last=last and b
        elif done<0:
            if op=='wake':
                if w>=0 and b:
                    w=-1
            elif w<0 and op=='lit':
                cl=cl or b==sign
                if fin:
                    v,cl=v and cl,False
            elif w<0 and op=='up':
                if new<0 and not b and v==(quant[i]=='A'):
                    new=i
                if not i:
                    if new<0:
                        done=int(v)
                    else:
                        w=new
        return w,done,v,cl,new,last

    z=[0,0,3,0] # 0 dead, 1 start, 2 after final 1, 3 accepted after its zero
    o=[0,0,0,0]
    pending=deque()
    index={}
    def allocate(state):
        if state in index:
            return index[state]
        a=state[0]
        if a<0:
            ci=a+m
        elif a<len(tasks)*B:
            ci=a%m
        else:
            ci=None
        c=clocks_used[ci][0] if ci is not None else 1
        base=len(z)
        index[state]=base
        pending.append((state,base,ci,c))
        z.extend(base+(i+1)%c for i in range(c))
        o.extend([0]*c)
        return base
    def begin(ctrl):
        return (0,ctrl,0,0,0)
    def step(state,ci,res):
        a,ctrl,carry,cand,best=state
        if a<0:
            if res!=(D-a)%clocks_used[ci][1]:
                return 0
            return allocate((a+1,ctrl,0,0,0))
        if ci is not None:
            q=clocks_used[ci][1]
            digit=((D-a-res)*pow(W,-1,q))%q
            task,off=divmod(a,B)
            k,bit=divmod(off//m,M)
            i=tasks[task][0]
            if task==0 and ctrl[0]>=0:
                i=ctrl[0]
            carry+=(vals[ci][digit]>>bit)&1
            if ci==m-1:
                carry-=((k*Q)>>bit)&1
                if bit==h-1-i:
                    cand=carry%2
                carry//=2
                if bit==M-1:
                    if carry>=0:
                        best=cand
                    carry=cand=0
                    if k==m-1:
                        ctrl=action(ctrl,task,bool(best))
                        best=0
        if a+1==W:
            w,done,_,_,_,last=ctrl
            if last:
                return 2 if done==1 else 0
            return allocate(begin((w,done,True,False,-1,True)))
        return allocate((a+1,ctrl,carry,cand,best))
    o[1]=allocate((-m,init,0,0,0))
    while pending:
        state,base,ci,c=pending.popleft()
        if ci is None:
            o[base]=step(state,ci,0)
        else:
            for rem,res in tables[ci].items():
                o[base+rem]=step(state,ci,res)
    return DFA(tuple(z),tuple(o),1,frozenset([3])),r0
