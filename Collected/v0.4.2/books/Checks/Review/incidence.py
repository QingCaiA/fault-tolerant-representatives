"""Enumerate by splitting off right leaves. No book code is imported."""
import itertools
from collections import Counter
def core(forest=(1,2,4,8,16),low=3):
    if len(forest)==1:
        yield ()
        return
    for mask in range(low,32):
        if mask.bit_count()<2:continue
        parts=[part for part in forest if mask&part]
        if len(parts)!=mask.bit_count():continue
        merged=sum(parts)
        new=tuple(part for part in forest if not mask&part)+(merged,)
        for rest in core(new,mask+1):yield (mask,)+rest
def trees():
    syms=[tuple(sum(1<<p[i] for i in range(5) if a>>i&1) for a in range(32))
          for p in (w+(4,) for w in itertools.permutations(range(4)))]
    seen=set()
    for backbone in core():
        # C,E are distinct right vertices; the six Ds are exchangeable.
        need=[max(0,2-sum(m>>i&1 for m in backbone)) for i in range(5)]
        mandatory=tuple(1<<i for i,t in enumerate(need) for _ in range(t))
        slack=8-len(backbone)-len(mandatory)
        if slack<0:continue
        for more in itertools.combinations_with_replacement((1,2,4,8,16),slack):
            masks=backbone+mandatory+more
            for c in sorted(set(masks)):
                rem=list(masks);rem.remove(c)
                for e in sorted(set(rem)):
                    ds=rem.copy();ds.remove(e)
                    key=min((pi[c],pi[e],*sorted(pi[m] for m in ds)) for pi in syms)
                    if key not in seen:
                        seen.add(key)
                        yield (key[0],*key[2:],key[1]),None
