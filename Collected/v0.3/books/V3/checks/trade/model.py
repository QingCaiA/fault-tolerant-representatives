"""Build physical two-block rows. Indices start at 1, key numbers are low bits first."""
from dataclasses import dataclass
from itertools import product

FIVE = dict(zip([0,1,2,4,5,8,9,10,11,12,15,21,22,25,26],
                [2,-1,-1,-2,2,-1,-1,1,1,1,-1,-1,1,1,-1],strict=True))
THREE = {s:(-1)**s.bit_count() for s in range(8)}
SIDES = 'LR'

@dataclass(frozen=True)
class Row:
    role: str
    group: str
    j: int
    parts: tuple
    @property
    def name(self): return f'{self.role}.{self.group}.{self.j}'
    @property
    def price(self): return 1 if self.role=='A' else 2
    @property
    def used(self): return self.parts[0] | self.parts[1]

class Market:
    def __init__(self, batches, *, family=None):
        assert batches and min(batches)>0
        self.ks=tuple(batches)
        self.m=1+sum(batches)
        self.family=family
        self.demands={i:{f'u{i}0'} for i in SIDES}
        self.cover={i+'0':{f'u{i}0'} for i in SIDES}
        for h,k in enumerate(batches,1):
            ds=set()
            for i,j in product(SIDES,range(1,k+1)):
                tag=f'{i}{h}-{j}'
                u='u'+tag
                self.cover[tag]={u}
                self.demands[i].add(u)
                ds.add(u)
            self.cover['D'+str(h)]=ds
        if family is not None:
            # Arbitrary sets over positions 1,...,n, with one demand per side.
            assert len(batches)==1 and family
            del self.cover['D1']
            for t,E in enumerate(family,1):
                assert set(E)<=set(range(1,self.m))
                self.cover['D'+str(t)]={f'u{i}1-{j}' for j in E for i in SIDES}
        self.p=len(family) if family is not None else len(batches)
        self.base=14*self.m+18*self.p
        self.groups=tuple(self.cover)
        rows=[]
        for g in self.groups:
            d=self.keys(g)
            for s in (FIVE if d==5 else THREE):
                parts=[]
                for i in SIDES:
                    names=self.demands[i]-self.cover[g]
                    if self.active(g,i):
                        names.add(f'a{i}.{g}')
                        names.update(f'z{i}.{g}.{t}' for t in range(1,6))
                        for t in range(1,d+1):
                            prefix='x' if s & (1<<(t-1)) else 'w'
                            names.add(f'{prefix}{i}.{g}.{t}')
                    parts.append(frozenset(names))
                rows.append(Row('A',g,s,tuple(parts)))
            for t in range(1,d+1):
                parts=[]
                for i in SIDES:
                    names={f'c{i}.{g}.{t}'}
                    for h in self.groups:
                        if not self.active(h,i):continue
                        prefix='x' if h==g else 'z'
                        names.add(f'{prefix}{i}.{h}.{t}')
                    for b in range(1,d+1):
                        side='R' if b==3 and g[0]!='L' else 'L'
                        if b!=t and side==i:names.add('y'+str(b))
                    parts.append(frozenset(names))
                rows.append(Row('B',g,t,tuple(parts)))
        self.rows=tuple(rows)
        self.index={e.name:e for e in rows}
        self.queries=(None,*sorted(set().union(*(e.used for e in rows))))

    @staticmethod
    def keys(g):return 5 if g[0]=='D' else 3
    @staticmethod
    def active(g,i):return g[0] in (i,'D')
    def selected(self,u):
        return sorted(range(1,self.p+1),key=lambda h:-self.ks[h-1])[:u]
    def plan(self,u,nested=False):
        assert self.family is None
        chosen=self.selected(u)
        groups=[i+'0' for i in SIDES]
        choice={g:1 for g in self.groups if g[0]!='D'}
        for h,k in enumerate(self.ks,1):
            g='D'+str(h)
            if h in chosen:
                groups.append(g)
                choice[g]=0 if nested else 1
            else:
                groups.extend(f'{i}{h}-{j}' for i,j in product(SIDES,range(1,k+1)))
                choice[g]=-1
        return self.weights(choice),groups
    def weights(self,choice):
        """Twice the actual row weight. Zero marks deletion."""
        v={}
        for e in self.rows:
            a=2
            if e.role=='A':
                delta=FIVE[e.j] if e.group.startswith('D') else 2*THREE[e.j]
                a+=choice[e.group]*delta
            if a:v[e.name]=a
        return v

def div(x,y):return (x+y-1)//y
def bits(x):return (x-1).bit_length()

def least_k(a,b,d,L,R):
    return max(div(a,L),div(b,R),div(a+b,L+R-1),div(a+b+d,L*R))

def least_bits(a,u,K):
    t=bits(div(a,K))
    return max(2*t+int(K*(2*(1<<t)-1)<2*a),bits(div(2*a+u,K)))

def assign(labels,K,L,R):
    """Give one slot (private, left, right) per label. Label starts with its axis."""
    slots=list(product(range(K),range(L),range(R)))
    used={}
    for i in 'LRD':
        allowed=[s for s in slots if s not in used and
                 (i=='D' or (i=='L' and s[2]==0) or (i=='R' and s[1]==0))]
        allowed.sort(key=lambda s: s[1:]==(0,0))
        for g in labels:
            if g[0]!=i:continue
            if not allowed:raise ValueError("insufficient capacity")
            used[allowed.pop(0)]=g
    assert len(used)==len(labels)
    return {g:s for s,g in used.items()}

def compile_policy(M,u,K,L,R):
    weights,groups=M.plan(u)
    slots=assign(groups,K,L,R)
    enc=[{},{}]
    for g in groups:
        row=M.index[f'A.{g}.0']
        for side,data in enumerate(row.parts):
            code=slots[g][1+side]
            assert enc[side].setdefault(data,code)==code
    first={}
    for q in M.queries:
        e=next(M.index[f'A.{g}.0'] for g in groups if q not in M.index[f'A.{g}.0'].used)
        key=(slots[e.group][0],enc[0][e.parts[0]],enc[1][e.parts[1]])
        first[q]=(e.name,key)
    second={}
    for g,slot in slots.items():
        row=M.index[f'A.{g}.0']
        options=[e for e in M.rows if e.name in weights and row.used.isdisjoint(e.used)]
        second[slot]={q:next(e.name for e in options if q not in e.used) for q in M.queries}
    return weights,slots,enc,first,second
