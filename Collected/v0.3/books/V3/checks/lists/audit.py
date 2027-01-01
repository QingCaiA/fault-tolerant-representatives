"""Independent m=3 audit. No import of verify.py. Uses integer masks and exact counts."""
from collections import Counter,defaultdict
from itertools import product,combinations,permutations
from pathlib import Path
from math import prod
import json, argparse
from indices import Index

BASE=Path(__file__).resolve().parent
data=json.loads((BASE/'local3.json').read_text(encoding='utf8'))
expected=json.loads((BASE/'finite.json').read_text(encoding='utf8'))[0]
A,B,C=range(3),range(3,6),range(6,9)
e=9
q=10
E,F=range(3),range(3,7)
def bit(j):return 1<<j
def mask(s):return sum(bit(i) for i in set(s))
def number(key):return mask(int(i) for i in key.split(','))
def gen(typ):
    raw=defaultdict(list)
    # Position-by-position extension, no occupation-layer formulas.
    L=([7,56,960,63+512+1024] if typ==0 else [7,127,127])
    def extend(ids,used):
        if len(ids)==len(L):
            raw[used].append(tuple(ids))
            return
        avail=L[len(ids)]&~used
        while avail:
            p=avail&-avail
            extend(ids+[p.bit_length()-1],used+p)
            avail-=p
    extend([],0)
    known={number(k):sorted(map(tuple,v)) for k,v in data[['local_ids','tail_ids'][typ]].items()}
    assert known==dict(raw)
    return raw
loc,tail=gen(0),gen(1)
X=[x for x in loc if not x&1024]
T=[x for x in loc if x&1024]
G=[x for x in X if x&512 and x&448]
safe_tail=[x for x in tail if (x&7).bit_count()==1]

def local_delta(a,b,x):
    if not x&512:return 0
    if x&448:return int(x&7==bit(a) and x&56==bit(b))
    return -2*int(bool(x&bit(a)) and bool(x&bit(b)))
def side_delta(r,x):
    a,=[z for z in E if r&bit(z)]
    b,c=[z for z in F if r&bit(z)]
    u,v=[z for z in E if z!=a]
    return int(x in (r,7))-int(x in (mask([a,u,b]),mask([a,v,c])))
H=[{x:local_delta(a,b,x) for x in X} for a,b in product(A,B)]
D=[{x:side_delta(r,x) for x in tail} for r in safe_tail]
assert all([h[number(k)] for k in data['ordinary']]==row for h,row in zip(H,data['H']))
assert {tuple(sorted((k,v) for k,v in d.items() if v)) for d in D}=={
    tuple(sorted((number(k),v) for k,v in d.items())) for d in data['tail_signs']}
N=(len(X)**3+3*len(T)*len(X)**2)*len(tail)
order=Index(X,T,tail)
assert order.N==N
def weight(ids):
    if len(ids)!=15:raise ValueError('Need 4+4+4+3 local labels')
    z=[tuple(ids[:4]),tuple(ids[4:8]),tuple(ids[8:12]),tuple(ids[12:])]
    y=list(map(mask,z))
    raw=[loc,loc,loc,tail]
    if any(r not in l.get(x,()) for r,x,l in zip(z,y,raw)) or sum(bool(x&1024) for x in y[:3])>1:
        raise ValueError('Illegal original injection')
    selected=any(x&1024 for x in y[:3])
    fullmask=sum((x&1023)<<(10*i) for i,x in enumerate(y[:3]))+(int(selected)<<30)+(y[3]<<31)
    idx=order.rank(y)
    assert 1<=idx<=N and order.unrank(idx)==tuple(y)
    delta=prod(sum(h.get(x,0) for h in H) for x in y[:3])*sum(d[y[3]] for d in D)
    critical=all(x in G for x in y[:3]) and y[3] in safe_tail
    if critical:assert delta==1
    s=prod(len(l[x]) for l,x in zip(raw,y))
    return dict(id=ids,mask=fullmask,index=idx,critical=critical,exponent=None if critical else order.bits*idx,
                correction=delta,denominator=s)

def count_audit():
    # Histogram states: number of q uses yesterday, number of ordinary bans today,
    # and whether ANY of the group perturbations has survived on the prefix.
    st=Counter({(0,0,True):1})
    tests=0
    for raw,fs,n in [(loc,H,10)]*3+[(tail,D,7)]:
        h=Counter()
        for y,ids in raw.items():
            for ban in [0]+list(map(bit,range(n))):
                possible=any(sum(v for x,v in f.items() if not x&(y|ban)) for f in fs)
                h[(int(raw is loc and y&1024!=0),int(bool(ban)),possible)]+=len(ids)
        nxt=Counter()
        for (i,b,v),a in st.items():
            for (j,c,w),d in h.items():
                if i+j<=1 and b+c<=1:nxt[i+j,b+c,v and w]+=a*d
        st=nxt
    assert not any(ok and n for (_,_,ok),n in st.items())
    ids=sum(n for (_,b,_),n in st.items() if b==0)
    # "No local ban" represents both the empty ban and a ban on q.
    queries=sum(n*(2-b) for (_,b,_),n in st.items())
    assert queries==39*ids
    assert all(sum(v for x,v in d.items() if not x&z)==0 for d in D for z in [0]+list(map(bit,range(7))))
    total=queries*24+39
    assert total==expected['physical_history_tests'] and ids==expected['original_ids']
    return dict(states={str(k):v for k,v in st.items()},after_merged_first_ban=queries,physical_tests=total)
def rank(rows):
    p=1009
    basis={}
    for v in rows:
        d={i:s%p for i,s in enumerate(v) if s%p}
        while d:
            i=max(d)
            if i not in basis:
                z=pow(d[i],-1,p)
                basis[i]={k:w*z%p for k,w in d.items()}
                break
            z=d[i]
            for k,w in basis[i].items():
                t=(d.get(k,0)-z*w)%p
                if t:d[k]=t
                else:d.pop(k,None)
    return len(basis)
def dims():
    # Build operators directly from masks, and count null directions by owner.
    normal=[[int(not x&y) for x in X] for y in X]
    owners=[[int(not x&y) for x in T] for y in X]
    joint=[a+b for a,b in zip(normal,owners)]
    hv=rank([[h[x] for x in X] for h in H])
    assert rank(normal)+hv==len(X)
    assert rank(owners)==len(T)
    assert rank([[sum(h[x] for x in X if not y&x) for h in H] for y in T])==hv
    assert rank([[sum(h[x] for x in X if x&bit(c) and not y&x) for h in H]
                 for c,y in product(C,X)])==hv
    # Sum of the images in a common normal-history slot; the overlap gives cancellations.
    overlap=rank(normal)+rank(owners)-rank(joint)
    kernel_ordinary=hv**3
    kernel_owners=3*(len(T)*hv**2+overlap**2*hv)
    base=len(X)**3+3*len(T)*len(X)**2
    ra=rank([[int(not x&y) for y in tail] for x in tail])
    assert ra==len(tail)-1
    # Opening restrictions: isolated columns and independent kernel tests for
    # ALL active tail footprints, allowing every choice of missing E as well.
    id0=[X[0]]*3
    names=[]
    for i,x in product(range(3),loc):
        z=id0.copy();z[i]=x
        row=[1]+[int(bool(a&bit(b))) for a in z for b in range(10)]+[int(bool(x&1024))]
        names.append(row+[1,1,1]+[0]*4)
    for u in tail:
        if u==7:continue
        names.append([1]+[sum(v for a,v in H[0].items() if a&bit(b))*sum(H[0].values())**2
            for i in range(3) for b in range(10)]+[0]+[int(bool(u&bit(b))) for b in range(7)])
        total=sum(H[0].values())**3
        for k in [0,32,33,34,35,36,37,38]:names[-1][k]*=total
    op=rank(names)
    assert op==len(names[0])-2
    r=ra*(base-kernel_ordinary-kernel_owners)+op
    assert r==expected['rank_all']
    contrasts=len(G)**3*len(safe_tail)-rank([[h[x] for x in G] for h in H])**3*len(safe_tail)
    z=r-contrasts
    assert z==expected['Z'] and z+len(C)**3-1==expected['J']
    return dict(null_without_q=kernel_ordinary,null_with_q=kernel_owners,opening=op,
                rank=r,lost_dimension=contrasts,Z=z,J=z+len(C)**3-1)
def policy():
    def external(a):
        i,j=a
        return 10*i+j if i<3 else 31+j
    names={str((i,j)):bit(external((i,j))) for i in range(4) for j in range(10 if i<3 else 7)}
    names.update({'None':0,'q':bit(30)})
    paths=data['original_policy']
    assert paths.keys()==names.keys()
    count=0
    for b,row in paths.items():
        w=weight(sum(row['day1'],[]))
        assert not w['mask']&names[b] and w['critical']==(b=='q')
        assert row['day2'].keys()==names.keys()
        for c,t in row['day2'].items():
            v=weight(sum(t,[]))
            assert not v['mask']&(names[c]|w['mask'])
            count+=1
    # For every outside ban build a nonzero 2-by-2 alternating contrast inside
    # safe q-rows, uniform in the two free C coordinates.
    for b,ban in names.items():
        if b=='q':continue
        i=next((i for i in range(3) if (ban>>(10*i))&1023),0)
        t=next(x for x in T if not ((x&1023)<<(10*i))&ban)
        r=next(x for x in safe_tail if not (x<<31)&ban)
        co=[]
        for v,w in product((6,7),repeat=2):
            a=[loc[mask([0,3,9,j])][0] for j in (v,w)]
            a.insert(i,loc[t][0]);a.append(tail[r][0])
            wt=weight(sum(a,()))
            assert not wt['mask']&ban and not wt['correction']
            co.append(wt['exponent'])
        assert len(set(co))==4
    return dict(paths=count,contrast_certificates=len(names)-1)
if __name__=='__main__':
    if not __debug__:raise SystemExit('Use Python without -O.')
    ap=argparse.ArgumentParser()
    ap.add_argument('--id',nargs=15,type=int)
    arg=ap.parse_args()
    if arg.id:print(json.dumps(weight(arg.id),indent=2))
    else:
        print(json.dumps(dict(history=count_audit(),dimensions=dims(),strategy=policy(),
            weight_examples=[weight(sum(data['original_policy'][b]['day1'],[])) for b in ['q','None']]),indent=2))

