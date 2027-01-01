"""Volume III. Checks built from the original rows, not from a derived graph."""
from itertools import product, combinations
from fractions import Fraction
from pathlib import Path
import subprocess,sys,json
from days.menu import menu
if not __debug__:
    raise RuntimeError("Assertions must be enabled.")
base=Path(__file__).resolve().parent
def requests(rows):
    return [frozenset()]+[frozenset([a]) for a in sorted(set().union(*rows))]
def audit(rows):
    return [[i for i,s in enumerate(rows) if s.isdisjoint(Y|q)]
            for Y in [frozenset()]+rows for q in requests(rows)]
def covers(tests,S):
    return all(not a or any(i in S for i in a) for a in tests)
def exact(tests,w,x):
    return all(sum(w[i]-x[i] for i in a)==0 for a in tests)
def profile(rows,S,days=3):
    # After j iterations, U consists of rows from which j more moves can be made.
    S=set(S)
    def robust(t):
        return t and not set.intersection(*(set(rows[i]) for i in t))
    U=S
    out=[]
    for d in range(1,days+1):
        out.append(bool(robust(U)))
        nxt={i for i in S if robust([j for j in U if rows[i].isdisjoint(rows[j])])}
        if nxt==U:
            return out+[out[-1]]*(days-d),out[-1]
        U=nxt
    return out,None
def rank(mat):
    piv={}
    for a in mat:
        q=list(map(Fraction,a))
        for j,x in enumerate(q):
            if not x:continue
            if j not in piv:
                piv[j]=[y/x for y in q]
                break
            q[:]=[u-x*v for u,v in zip(q,piv[j])]
    return len(piv)
def roster():
    rows=list(map(frozenset,combinations(range(5),2)))
    req=requests(rows)
    pairs=[[j for j,z in enumerate(rows) if y.isdisjoint(z)] for y in rows]
    mn=[11,11]
    for size in range(11):
        for ss in combinations(range(10),size):
            S=set(ss)
            if size<mn[1] and profile(rows,S)[0][-1]:
                mn[1]=size
            if size>=mn[0]:continue
            free=[{i for i in S if rows[i].isdisjoint(q)} for q in req]
            mid=[{i for i in S if t.intersection(pairs[i])} for t in free]
            if all(a&b&c for a,b,c in product(mid,free,mid)):mn[0]=size
    assert mn==[5,10] and len({a[0] for a in audit(rows) if len(a)==1})==10
    print('Roster: 1024 subsets, three days. Foresight 5, online 10, day-two audit forces all 10.')
    c=[1,2,4,9]
    scores=[x+sorted(c[:i]+c[i+1:])[1] for i,x in enumerate(c)]
    assert scores==[5,6,6,11] and sorted(scores)[1]==6
    print('Budget: opening scores',scores,'minimum 6.')
def cube():
    bits=list(product(range(2),repeat=3))
    rows=[frozenset(['c']+[f'x{i}{u}' for i,u in enumerate(b,1)]) for b in bits]
    rows.extend(frozenset(s.split()) for s in ('x10 t2 t3 p1','x20 t1 t3 p2',
              'x30 t1 t2 p3','x20 x21 x30 d'))
    tests=audit(rows)
    assert len(tests)==195
    assert rank([[i in a for i in range(12)] for a in tests])==11
    def ok(S):
        return covers(tests,S) and profile(rows,S)[0][1]
    winning=[S for t in range(13) for S in combinations(range(12),t) if ok(S)]
    assert min(map(len,winning))==8
    sig=[(-1)**sum(b) for b in bits]+[0]*4
    for wt in [1,2]:
        w=[wt]+[1]*11
        z,j=[],[]
        for t in (1,-1,0):
            x=[u+t*v for u,v in zip(w,sig)]
            assert min(x)>=0 and exact(tests,w,x)
            S={i for i,v in enumerate(x) if v}
            z.append(len(S))
            if ok(S):j.append(len(S))
        assert z==[8,7+wt,12] and j==[7+wt,12]
        print('Cube: w000',wt,'contexts',len(tests),'rank 11, Z/O/J',min(z),8,min(j))

def square():
    for r in (2,3,5,10):
        m=menu(r)
        rows=[frozenset(i.names) for i in m]
        ids={a.key:i for i,a in enumerate(m)}
        L,R=([getattr(a,k) for a in m] for k in ('L','R'))
        kept=[{i for i,a in enumerate(x) if a} for x in (L,R)]
        short={ids[k] for k in 'P0 P1 V0 V1 U0 U1 W0 W1 Q1 Q2 N T F1_1 F2_2 Sh Zh'.split()}
        col=audit(rows)
        assert len(col)==(r*r+7*r+15)*(4*r+47)
        assert exact(col,L,R) and len(short)==16
        assert [len(s) for s in kept]==[5*r+12,r*r+3*r+12]
        for i,S in enumerate(kept+[short]):
            assert covers(col,S)
            res,forever=profile(rows,S,len(S)+1)
            assert res[:3]==[True,True,bool(i)] and forever==bool(i)
        print('Day three: r',r,'original',len(rows),'tests',len(col),'L/R',*map(len,kept),
              'L loses day 3. R and the 16-row witness win indefinitely.')
def groups():
    for m in (3,4):
        K=set(range(3))
        rows=[];w=[];ids=[];q=[]
        for i in range(m):
            for t in range(8):
                x={j for j in K if (t>>j)&1}
                rows.append(frozenset([f'a{i}']+[f'x{k}.{j}' for k in range(m) for j in K if k!=i or j in x]))
                ids.append((i,t));w.append(1+int(len(x)==1));q.append((-1)**len(x))
            for j in K:
                rows.append(frozenset([f'x{i}.{j}']+[f'y{k}' for k in K-{j}]))
                ids.append((i,8+j));w.append(1);q.append(0)
        tests=audit(rows)
        N=[frozenset(j for j,v in enumerate(rows) if u.isdisjoint(v)) for u in rows]
        def env(S):return 1+len({N[i].intersection(S) for i in S})
        def sub(theta):
            x=[a+b*theta[i] for a,b,(i,t) in zip(w,q,ids)]
            assert exact(tests,w,x)
            S={i for i,v in enumerate(x) if v}
            assert covers(tests,S)
            return S
        L=sub([-1]*m);R=sub([1]*m);T=sub([0,0]+[1]*(m-2));allrows=set(range(len(w)))
        assert [len(x) for x in [L,R,T,allrows]]==[7*m,10*m,10*m+2,11*m]
        assert [env(x) for x in [L,R,T,allrows]]==[6*m+2,10*m+1,10*m+2,10*m+2]
        assert not profile(rows,L)[0][1] and profile(rows,R)[0][1]
        def replace(S):return all({N[i] for i in a}=={N[i] for i in a if i in S} for a in tests)
        assert replace(T) and not replace(R)
        print('Action: groups',m,'joint/replacement/replay',len(R),len(T),len(w),
              'states deployed/original',env(R),env(allrows))
def matching():
    # Color i uses a public name or, for the last two colors, a private edge.
    A=range(1,8)
    opts=[list(A)]*3+[list(A)+[-1,-2]]*2
    pack={}
    for f in product(*opts):
        Y=frozenset(a for a in f if a>0)
        if len(Y)!=sum(a>0 for a in f):continue
        c=20-f.count(-1)
        w,k,_=pack.get(Y,(0,100,None))
        pack[Y]=(w+1,min(c,k),f if c<k else pack[Y][2])
    rows=list(pack);w=[pack[r][0] for r in rows]
    assert sum(w)==6720 and len(rows)==91
    assert all(a=={3:24,4:96,5:120}[len(r)] and c==15+len(r)
               for r,(a,c,f) in pack.items())
    edges={(1,2):720,(3,4):720,(5,6):360,(5,7):360,(6,7):360}
    x=[v if len(r)<5 else edges.get(tuple(sorted(set(A)-r)),0) for r,v in zip(rows,w)]
    checks=audit(rows)
    assert sum(v>0 for v in x)==75 and exact(checks,w,x)
    assert all(not a or any(len(rows[i])==3 and x[i] for i in a) for a in checks)
    assert profile(rows,{i for i,r in enumerate(rows) if len(r)==3})[1]
    print('Matchings: 6720 assignments, 91 footprints, 75 stored,',len(checks),'merged tests.')

def run(file,*args,as_json=False):
    p=base/file
    out=subprocess.run([sys.executable,'-B','-X','utf8',p.name,*args],cwd=p.parent,
                       check=True,stdout=subprocess.PIPE).stdout.decode('utf8')
    if as_json:return json.loads(out)
    print(out.strip().replace('\r\n','\n'))
def further():
    d=run('days/obstruction.py','2','3','5','10',as_json=True)
    print('Obstruction: number of minimum six-word sets',
          [a['losing_roots']['s']['count'] for a in d])
    s=run('lists/verify.py',as_json=True)
    assert s==json.loads((base/'lists/finite.json').read_text('utf8'))
    print('Fifteen positions: (m,Z,J)',[(a['m'],a['Z'],a['J']) for a in s])
    run('lists/indices.py')
    a=run('lists/audit.py',as_json=True)
    assert a['strategy']==dict(paths=1521,contrast_certificates=38)
    print('Grouped cross-check:',a['strategy'])
    run('trade/check.py')
    run('trade/channels.py')
    t=run('three8.py',as_json=True)
    assert t['totals']['orbits']==590 and t['classes']['win']['full_column_rank_mod_p']==336
    print('Three lists:',t['totals'],'winning representatives 336, each full column rank.')
    large=run('large/verify.py',as_json=True)
    assert large==json.loads((base/'large/checks.json').read_text('utf8'))
    from large.verify import boards,GROUPS,A,S
    assert boards(GROUPS,A,S)[4]==json.loads((base/'large/lists52.json').read_text('utf8'))
    print('52 positions:',large['probes']['types'],'types,',large['strategy']['paths'],
          'paths. Extra support before opening:',large['support']['three_price'],
          'full gap interval:',large['gap_interval'])
    v=run('large/variants.py',as_json=True)
    assert v==json.loads((base/'large/variants.json').read_text('utf8'))
    assert boards(GROUPS,14,8)[4]==json.loads((base/'large/lists47.json').read_text('utf8'))
    assert [a['gap_interval'] for a in v]==[[904,1112],[894,1122]]
    for a in v:
        assert a['direct_joint_rows']-a['all_deleted_table_rows']==1008
        print('Direct tables:',a['boards'],'positions,',a['paths'],'request pairs. Minima gap bounded by',a['gap_interval'])
if __name__=='__main__':
    roster();run('domains.py');cube();square();groups();matching();further()
    run('check8.py')
    run('check14.py')
    run('check15.py')
    print('All finite checks passed.')
