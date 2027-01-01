"""Physical seven-name rows. The only inputs are the integer r and the request."""
from dataclasses import dataclass, asdict
from itertools import product
from pathlib import Path
import argparse, json
if not __debug__:
    raise RuntimeError("Assertions required: remove -O.")

@dataclass(frozen=True)
class Row:
    key: str
    names: tuple[str, ...]
    L: int
    R: int

    @property
    def w2(self):
        return self.L + self.R  # twice the input mass

def menu(r):
    assert r >= 2
    rows = []
    def add(key,names,l=1,h=1):
        names = tuple(names) + tuple(f"{key}.{k+1}" for k in range(7-len(names)))
        assert len(names)==len(set(names))==7 and l+h>0 and min(l,h)>=0
        rows.append(Row(key,names,l,h))
    def x(key,word,a,b,z,mass):
        names = ["c",*(f"x{k}{v}" for k,v in enumerate(word,1)),f"a{a}",f"b{b}",z]
        left = word.count("1")%2 == 0
        add(key,names,mass*left,mass*(not left))
    for z,m in [('g',r*(r-1)),('h',r)]:
        x('Z'+z,'000',0,0,z,m)
        x('S'+z,'001',0,0,z,m)
    for i in range(1,r+1):
        x(f"A{i}",'011',i,0,'g',r)
        x(f"G{i}",'101',0,i,'g',r-1)
        x(f"H{i}",'101',0,i,'h',1)
        x(f"C{i}",'110',i,i,'g',r)
        x(f"D{i}",'010',i,0,'g',r)
        x(f"B{i}",'100',0,i,'h' if i==1 else 'g',r)
        for j in range(1,r+1):
            x(f"F{i}_{j}",'111',i,j,'g',1)
    for k in [0,1]:
        add(f"P{k}",['x10','t2','t3',f'u{k}'])
        add(f"V{k}",['x20','t1','t3',f'v{k}'])
        add(f"U{k}",['s','c',f'u{1-k}',f'v{1-k}'])
        add(f"W{k}",['s','g','a0',f'u{1-k}',f'v{k}'])
    for i in range(1,r+1):
        add(f"Q{i}",['t1','t2','x30','h',f'a{i}'])
    add('N',['s','t1','t2','t3'])
    add('T',['s','t1','t2','t3','x30'])
    n = r*r+7*r+14
    assert n==len(rows)==len({w.key for w in rows})==len({frozenset(w.names) for w in rows})
    assert len(set().union(*(w.names for w in rows))) == 4*r+46
    return rows

def members(m):
    while m:
        bit = m & -m
        yield bit.bit_length()-1
        m -= bit

class Game:
    def __init__(self,r):
        self.r, self.rows = r,menu(r)
        self.ids = {w.key:i for i,w in enumerate(self.rows)}
        self.N = len(self.rows)
        self.full = (1<<self.N)-1
        self.S = [frozenset(w.names) for w in self.rows]
        self.names = sorted(set.union(set(),*self.S))
        self.avoid = {q:sum(1<<i for i,s in enumerate(self.S) if q not in s)
                      for q in ['-']+self.names}
        self.near = [sum(1<<j for j,b in enumerate(self.S) if a.isdisjoint(b)) for a in self.S]
        self.hist = [self.full]+self.near
        self.cols = sorted({h&a for h in self.hist for a in self.avoid.values()},key=int.bit_count)
        self.L = sum(1<<i for i,w in enumerate(self.rows) if w.L)
        self.R = sum(1<<i for i,w in enumerate(self.rows) if w.R)
        self.small = self.mask("P0 P1 V0 V1 U0 U1 W0 W1 Q1 Q2 N T F1_1 F2_2 Sh Zh".split())
    def mask(self,keys):
        return sum(1<<self.ids[k] for k in set(keys))
    def types(self,prefixes):
        return self.mask(k for k in self.ids if k[0] in prefixes)
    def keys(self,t):
        return [self.rows[i].key for i in members(t)]
    def covers(self,t):
        return all(t&m for m in self.cols if m)
    def robust(self,t):
        return all(t&a for a in self.avoid.values())
    def peel(self,t):
        return sum(1<<i for i in members(t) if self.robust(self.near[i]&t))
    def policy(self,core):
        assert core and self.peel(core)==core and self.robust(core)
        result = {}
        for key,h in [('-',self.full)]+[(self.rows[i].key,self.near[i]) for i in members(core)]:
            result[key] = {q:self.rows[next(members(h&a&core))].key for q,a in self.avoid.items()}
        return result

def example(r):
    g = Game(r)
    core = g.types("FPVQUW")
    return dict(r=r,price=1,weight="w2/2",requests=list(g.avoid),
                rows=[dict(asdict(w),w2=w.w2) for w in g.rows],
                O=g.keys(g.small), core=g.keys(core),
                R_policy=g.policy(core), O_policy=g.policy(core&g.small))
if __name__=="__main__":
    ap=argparse.ArgumentParser()
    ap.add_argument("--r",type=int,default=3)
    args=ap.parse_args()
    print(json.dumps(example(args.r),indent=1))
