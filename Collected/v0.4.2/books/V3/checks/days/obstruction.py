"""Independent finite minimization over ALL subsets of 3-day words.
At a fixed prefix the union of losing moves is enough. Count minimum sets.
"""
from menu import Game,members
import json,argparse

def relax(d,mask,n,count,wit):
    if mask not in d or n<d[mask][0]:
        d[mask]=n,count,wit
    elif n==d[mask][0]:
        old=d[mask]
        d[mask]=n,count+old[1],old[2]

def certificate(g):
    # Last request subset -> union of second moves it excludes.
    leaf={0:(0,1,())}
    for z,a in g.avoid.items():
        fail=sum(1<<j for j in members(g.L) if not g.near[j]&g.L&a)
        new=leaf.copy()
        for m,(n,k,w) in leaf.items():
            relax(new,m|fail,n+1,k,w+(z,))
        leaf=new
    # The empty set of suffixes has no second request at all.
    # A nonempty set with fail=0 can still block a move without any neighbor.
    # Track it separately; only singletons can minimize cost here.
    zero=[z for z,a in g.avoid.items() if all(g.near[j]&g.L&a for j in members(g.L))]
    tails=[(m,n,k,w) for m,(n,k,w) in leaf.items() if m]
    if zero:
        tails.append((0,1,len(zero),(zero[0],)))
    root={0:(0,1,())}
    peak=0
    for y,a in g.avoid.items():
        branches={0:(0,1,())}
        for dead,n,k,w in tails:
            fail=sum(1<<i for i in members(g.L) if not g.near[i]&g.L&a&~dead)
            relax(branches,fail,n,k,tuple((y,z) for z in w))
        new={}
        for f,(i,u,b) in root.items():
            for h,(j,v,c) in branches.items():
                relax(new,f|h,i+j,u*v,b+c)
        root=new
        peak=max(peak,len(root))
    out={}
    for x,a in g.avoid.items():
        possible=[(n,k,w) for m,(n,k,w) in root.items() if not g.L&a&~m]
        if possible:
            n=min(t[0] for t in possible)
            winners=[t for t in possible if t[0]==n]
            out[x]=dict(minimum=n,count=sum(t[1] for t in winners),example=winners[0][2])
    assert list(out)==['s'] and out['s']['minimum']==6
    assert out['s']['count']==len(g.avoid)**3
    return dict(r=g.r,tail_states=len(tails),peak=peak,losing_roots=out)

def can(g,table,words,last=None):
    if not words or not words[0]:
        return True
    for q in {w[0] for w in words}:
        choices=table&g.avoid[q]&(g.full if last is None else g.near[last])
        if not any(can(g,table,[w[1:] for w in words if w[0]==q],i)
                   for i in members(choices)):
            return False
    return True

def test(r):
    g=Game(r)
    words=[('s',f't{i}','-') for i in range(1,4)]+[('s','s',f't{i}') for i in range(1,4)]
    assert not can(g,g.L,words)
    assert can(g,g.R,words) and can(g,g.small,words)
    assert all(can(g,g.L,words[:i]+words[i+1:]) for i in range(6))
    return certificate(g)

if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('r',nargs='*',type=int,default=[2,3,4,5,7,10])
    print(json.dumps([test(r) for r in p.parse_args().r],indent=1))
