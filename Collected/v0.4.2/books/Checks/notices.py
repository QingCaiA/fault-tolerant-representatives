"""Enumerate four-day public histories. No third-party packages."""
from itertools import product
from functools import lru_cache
def cost(pair,lag):
    words=tuple(x for x in product("hr",repeat=4) if sum(i!=j for i,j in zip(x,x[1:]))==1)
    assert len(words)==6
    @lru_cache(None)
    def play(t,mask,cool):
        if t==4:return 0
        visible=max(0,t+1-lag)
        groups={}
        for i in mask: groups.setdefault(words[i][:visible],[]).append(i)
        def respond(paths):
            actions=[(pair[0],False)]
            if not cool: actions.append((pair[1],True))
            if len({words[i][t] for i in paths})==1: actions.append((1,False))
            return min(v+play(t+1,tuple(paths),flag) for v,flag in actions)
        return max(respond(group) for group in groups.values())
    return play(0,tuple(range(len(words))),False)
if __name__=="__main__":
    if not __debug__:raise RuntimeError("Assertions required")
    tables=[p for p in product([5,8],[3,5]) if p!=(5,3)]
    fees=[[cost(p,lag) for lag in [0,1,4]] for p in tables]
    assert fees==[[4,16,20],[4,15,22],[4,19,26]]
    assert [min(col) for col in zip(*fees)]==[4,15,20]
    assert [cost((5,3),lag) for lag in (1,4)]==[12,16]
    print("PASS",list(zip(tables,fees)))
