"""Cross-check structural formulas against perfect matchings on the physical edges."""
from itertools import product
from random import Random
import raw_edges as raw
from strip import Plan, family_a
from further import run
def verify(n, names):
    sol = raw.solve(n, names)
    plan = Plan(n, names)
    ids = {row: i for i, row in enumerate(sol["rows"])}
    tables = []
    for phase in plan.extra:
        tab = plan.table(phase)
        tables.append(sum(1 << ids[row] for row in tab))
        for (failure, mask), allowed in sol["answers"].items():
            row, cert = plan.answer(failure, mask, phase)
            if allowed:
                if not (row in tab and allowed >> ids[row] & 1 and cert is None):
                    raise ValueError("answer", n, names, failure, mask)
            elif row is not None or cert is None:
                raise ValueError("infeasible", n, names, failure, mask)
        for l in range(1,n+1):
            for r in range(l,n+1):
                projections = {tuple(e for e in row if l <= min(n,int(e[1:])) <= r)
                               for row in tab}
                if len(projections) != plan.count(phase,l,r):
                    raise ValueError("projection", n,names,l,r)
    if sorted(tables) != sol["tables"]:
        raise ValueError("minimal tables",n,names)
    if n<=3:
        for t in range(1 << len(ids)):
            good=all(not q or t & q for q in sol["answers"].values())
            if good != any(t & s == s for s in tables):
                raise ValueError("characterization",n,names,t)
    return len(sol["answers"])
def main():
    rng=Random(271828)
    for n in range(2,9):
        edges = list(raw._graph(n))
        cases = (product(("", "a", "b"),repeat=len(edges)) if n<=3 else
                 (rng.choices(["","a","b","c"],k=len(edges)) for _ in range(50)))
        count = queries = 0
        for case in cases:
            queries += verify(n,dict(zip(edges,case)))
            count += 1
        sol = raw.solve(n,family_a(n))
        if sol["shortest"] != n or sol["baseline"] != len(sol["rows"])-1:
            raise ValueError("family",n)
        print(n,count,queries,sol["shortest"],sol["baseline"],flush=True)
    run()
if __name__=="__main__":
    main()
