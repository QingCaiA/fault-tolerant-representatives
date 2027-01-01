"""Audit a local unpacked RAM 0.4 tree. Use python -B readers.py in the released tree.
The shortlex construction and the information bound are independent of the
book. Provided code is imported only as the object under test."""
import sys,itertools,json,hashlib
from pathlib import Path
if not __debug__:raise RuntimeError("Assertions required")
root=Path(__file__).resolve().parents[2]
E=root/'Checks'/'E'
sys.path.insert(0,str(E))
import reader,deploy,budget
alphabet='01#ABCDEFHJOQSWZ'
assert len(alphabet)==16
def words(A,n):
    return [''.join(t) for t in itertools.product(A,repeat=n)]
def independent(n,allowed,cut):
    order=[v for l in range(cut+1) for v in words(alphabet,l)]
    used=[{} for _ in range(3)]
    def put(t):
        for j,w in enumerate(t):
            assert w not in used[j]
            used[j][w]=t
    base=words('01',n)
    for x in ['J'+'1'*n]+['O'+v for v in base]+['D'+v for v in base if v not in allowed]:
        put((x,'HW'+x+'#','W'+x))
    for l in range(1,cut+1):
        a=min(allowed) if l==n else '0'*l
        put(('A'+a,'Q'+'1'*l,'C'+'1'*l))
        for v in words('01',l):
            put((('D' if v==a else 'A')+v,('E' if v==a else 'B')+v,'Z'+v))
    excluded={'F'+'0'*i for i in range(cut)}
    xx,zz=([v for v in order if v not in used[j] and v not in excluded] for j in [0,2])
    for x,z in zip(xx,zz):put((x,'H'+z+'#',z))
    yy=[v for v in order if v not in used[1]]
    for i,y in enumerate(yy):
        assert len(y)<=i
        put(('F'+'0'*i,y,'F'+'0'*i))
    return order,used
def match():
    count=0;edges=set()
    for n,allowed in [(1,{'0'}),(1,{'1'}),(1,{'0','1'}),(2,{'01','11'}),(3,{'000'}),(3,{'111','010'})]:
        # At length three, test an initial block to avoid either truncated rank tail.
        order,used=independent(n,allowed,3)
        s=reader.Seed(n,sorted(allowed))
        assert s.read(1,"F")==("F"+"0"*9,"F","F"+"0"*9)
        assert s.read(0,"F")==s.read(2,"F")==("F","","F")
        for j in range(3):
            for v in order:
                if len(v)>2 and not (len(v)==3 and v[0] in '01#ABCFH'):continue
                expected=used[j][v]
                got=s.read(j,v)
                assert got==expected,(n,j,v,got,expected)
                assert reader.op(*got[:2])==got[2]
                count+=1
        for j in range(3):
            for u,t in used[j].items():
                if u.startswith('HW') and u.endswith('#') or u.startswith(('Z','O','J','D','C')) and set(u[1:])<=set('01'):
                    assert s.read(j,u)==t
                    edges.add((n,tuple(sorted(allowed)),t))
    return {'prefix_tests':count,'extra_selected_edges':len(edges)}
def copies():
    d=json.loads((E/'inputs/large.json').read_text('utf8'))
    ans=json.loads((E/'answers/large.json').read_text('utf8'))
    obj=deploy.Deployment(d,ans)
    L,R,K,f,s=d['budget'];k=d['copies']
    # Same original row, different copy indices, publicly available right projection.
    cfg=budget.describe(d)
    assert R==2 and k==64 and cfg['L2']==R*2**k==2**65
    assert len(obj.rows)==9 and len(obj.rows)*(1<<k)==166020696663385964544
    assert obj.period==2**80+2
    assert len(set(r.right for r in obj.rows))<=R
    i=obj.supp[0]
    probes=[]
    for block in [0,1,(1<<k)-1]:
        key=obj.write(0,(i,block))
        assert obj.archive(0,key,lambda a:a in obj.rows[i].names)==(i,block)
        assert 0<=key[1]<cfg['L2'] and key[1]//R==block
        probes.append((block,key))
    assert probes[1][1][1]>=R
    assert len(obj.rows)*(1<<k)>L*R*K*2**s
    return {'base_rows':len(obj.rows),'copies_exponent':k,'listed_budget':d['budget'],
            'row_ids':len(obj.rows)<<k,'literal_max_archive_ids':L*R*K*2**s,
            'actual_right_alphabet':R<<k,'base_index':i,'block_keys':probes}
print(json.dumps(dict(reader=match(),copies=copies()),indent=2))
