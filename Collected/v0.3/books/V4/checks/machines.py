"""Sections 6 and 8, finite negative tests and inverse checks (Python 3.11+).

The three readers parse the tape u in increasing suffix length order.
Only a completed trigger, or the first bit of a valid two-bit trigger,
changes the default name. No files or third-party packages are needed.
"""
from itertools import product
from collections import Counter
import json

counts = Counter()

def check(ok, group):
    if not ok:
        raise ArithmeticError(group)
    counts[group] += 1

def single(k, hit):
    if not 1 <= hit <= k:
        raise ValueError((k, hit))
    return '0'*(hit-1) + '1' + '0'*(k-hit)

def ordinary(u):
    if len(u) < 2 or u[0] != '0':
        raise ValueError('not a reversed critical target')
    return '0'*len(u) if u[-1] == '0' else '01' + '0'*(len(u)-2)

# Single-counter instance. Reconstruct old endpoints by scanning previous
# whole cells backwards. A wrong output cannot force the ordinary branch.
def nameB(u):
    default = ordinary(u)
    m = len(u)
    if not u.startswith('0'*23+'1'):
        return default
    if m == 24:
        return '0'
    if m % 6 not in (0, 5):
        return default
    partial = m % 6 == 5
    v = u + ('0' if partial else '')
    endpoints = []
    for start in range(len(v)-6, 23, -6):
        op = int(v[start:start+4], 2)
        if op not in range(1, 11) or v[start+4] != '0':
            return default
        if start == len(v)-6:
            current = op
        elif v[start+5] == '1':
            endpoints.append((op, start+6))
    endpoints.append((0,24))
    J = next((m0 for op,m0 in endpoints if op in (1,4,5)),12)
    I = next((m0 for op,m0 in endpoints if op in (2,7,8)),24)
    p = endpoints[0][1]
    if current == 9 and 12 <= J < I <= p:
        if partial and m >= J+7:
            return single(m,m+1-(J+5))
        if not partial and u[-1]=='1':
            return single(m-J+5, m+1-I)
    if partial or u[-1] == '0':
        return default
    shortening = {1:p,2:p,3:J,4:J+6,5:J,7:I,8:I+6,10:p}
    if len(endpoints) >= 3:
        shortening[6] = endpoints[2][1]
    cut = shortening.get(current,0)
    return '0'*(m-cut) if 0 < cut < m else default

def blockB(op, length):
    unit = format(op,'04b')+'0'
    return (unit+'0')*(length-1)+unit+'1'

def checkB():
    h = '0'*23+'1'
    def names(u):
        return [nameB(u[:m]) for m in range(2,len(u)+1)]
    check(names(h)[-1]=='0','B_zero_step')
    for size in range(1,10):
        u = h+blockB(9,size)
        nms = names(u)
        k = len(nms[-1])
        overlap = k < 24
        collision = nms[-1] in nms[:-1]
        check(overlap==(size==1) and collision==(size>=2),'B_guard_padding')
    inc = ''.join(blockB(op,size) for op,size in zip([3,4,6,7],[2,3,4,4]))
    dec = ''.join(blockB(op,size) for op,size in zip([9,3,5,6,8],[9,9,9,26,18]))
    u = h+inc+dec
    nms = names(u)
    check(len(u)==528 and len(set(nms))==527,'B_528')
    check(nms[156-2].index('1')+1==55 and nms[107-2].index('1')+1==49,
          'B_different_columns')
    check(nameB(h+blockB(9,2))==single(29,13),'B_zero_guard')
    for size in range(1,12):
        q = h+blockB(3,size)
        nn = names(q)
        ok = len(nn[-1])>=24 and len(nn)==len(set(nn))
        check(ok==(size==2),'B_short_or_long_copy')
    for i in range(24):
        q = u[:i]+str(1-int(u[i]))+u[i+1:]
        if i:
            check(nameB(q)==ordinary(q),'B_bad_header')
    for bad in ['000001','111101','001111']:
        q = h+bad+blockB(3,2)
        check(nameB(q)==ordinary(q),'B_bad_command')
    check(nameB(h+blockB(3,2))!=ordinary(h+blockB(3,2)),'B_no_fallback')

# For the sixteen-bit tape, recover the blocks from the highest two bits
# of each cell's position numbering (15,16). Codes are read separately.
def name16(u):
    default = ordinary(u)
    n = len(u)
    if n%16 not in (0,15) or u[-1]!='1':
        return default
    stub = n%16==15
    v = u+('1' if stub else '')
    cells = [v[i:i+16] for i in range(0,len(v),16)]
    zero = '0'*16
    h = next((i for i,z in enumerate(cells) if z!=zero),len(cells))
    if h<4 or cells[h:h+3]!=['0000000010000000',zero,zero]:
        return default
    start=h+3
    endpoints=[i+1 for i in range(start,len(cells)) if cells[i][-1]=='1']
    if not endpoints or endpoints[-1]!=len(cells):
        return default
    regs = [[h,h+1,h+3],[h,h+1,h+3]]
    phase='action'
    step=0
    for end in endpoints:
        first=cells[start]
        op=int(first[5:9],2)
        if phase=='action' and step==0 and op==6:
            xx,yy=regs
            tail=[xx[1],xx[1],yy[0],yy[2],start,xx[0],xx[2],yy[1],yy[1]]
            phase='tail'
        delta=0
        if phase=='action':
            if op not in (2,3,4,5):
                return default
            if step==0:
                active=op
                x,y,z=regs[(op-2)//2]
                todo=[y]*4+[x,x,z,z]
                left=start
            if active!=op:
                return default
            if step==3:
                middle=end
            if step==7:
                delta=op%2
                regs[(op-2)//2]=[left,middle,end]
            offers=[(todo[step],2)]
            step=(step+1)%8
            holes='01000'
        elif phase=='tail':
            if op!=6:
                return default
            offers=[(tail[step],2)]
            holes='01000'
            if step==3:
                A=end
            if step==8:
                B=end
                phase='first'
            step+=1
        elif phase=='first' and op in (7,8):
            nested=op-7
            offers=[(A,3+nested)]
            holes='00110'
            phase='second'
        elif phase=='second' and op==9:
            offers=[(B,4-nested),(A,5)]
            if nested:
                offers.reverse()
            holes='00001'
            phase='extra'
        elif phase=='extra' and op in (10,11):
            offers=[(start,3+op-10),(start,4-(op-10))]
            holes='00110'
        else:
            return default
        # Rebuild each segment completely, including a one-cell segment.
        expected=holes+format(op,'04b')+'0'*(16*(end-start)-9)
        expected=expected[:-2]+('11' if len(offers)==2 else '01')
        if expected != v[16*start:16*end]:
            return default
        start=end
    if stub and len(offers)!=2:
        return default
    old,residue=offers[0 if stub else -1]
    # Check the first output blank at the prescribed signed offset.
    shift=16*delta-residue-int(stub)
    check(-6<=shift<=14,'16_offset')
    k=n-(16*old+shift)
    check(2<=k<n,'16_length')
    return '0'*k

def segment(code, length, marks, stops):
    w=['0']*(16*length)
    w[5:9]=format(code,'04b')
    for i in marks:
        w[i-1]='1'
    for i in range(stops):
        w[-1-i]='1'
    return ''.join(w)

def tape16(eta, defect=0, h=4, extra=False):
    # Empty action word. The vector is computed independently of the reader.
    sizes=[h+1,h+1,h,h+3,h+3,h,h+3,h+1,h+1]
    A=h+3+sum(sizes[:4])
    B=h+3+sum(sizes)
    u='0'*(16*h)+segment(1,3,[],0)
    u+=''.join(segment(6,q,[2],1) for q in sizes)
    u+=segment(7+eta,A,[3,4],1)+segment(9,A+defect,[5],2)
    if extra:
        u+=segment(10+eta,B+2*A,[3,4],2)
    return u

def actions16():
    # Do all four codes address the correct register and add the correct
    # bit? Use one action on each tape and check the three final requests.
    for x,y,eta in product(range(2),repeat=3):
        u='0'*64 + segment(1,3,[],0)
        registers=[]
        for code,bit in [(2+x,x),(4+y,y)]:
            i=len(u)//16
            for step,n in enumerate([5,5,5,5,4,4,7,7+bit],1):
                k=len(u)+2
                u+=segment(code,n,[2],1)
                check(name16(u)=='0'*k,'action_hole')
                if step==4:
                    j=len(u)//16
            registers.append((i,j,len(u)//16))
        (i,j,k),(l,m,n)=registers
        T=len(u)//16
        for step,size in enumerate([j,j,l,n,T,i,k,m,m],1):
            hole=len(u)+2
            u+=segment(6,size,[2],1)
            check(name16(u)=='0'*hole,'tail_hole')
            if step==4:
                A=len(u)//16
        B=len(u)//16
        check(B-2*A==x-y,'signed_difference')
        u+=segment(7+eta,A,[3,4],1)
        t=len(u)//16
        check(name16(u)=='0'*(16*B+3+eta),'first_claim')
        u+=segment(9,B-A,[5],2)
        tryJ=name16(u if eta else u[:-1])
        tryK=name16(u[:-1] if eta else u)
        check(tryJ=='0'*(16*B+4-eta),'second_claim')
        check((tryK=='0'*(16*t+5))==(x==y),'third_claim')
        if x!=y:
            pos=len(tryK)
            check(name16(u[:pos])==tryK,'mismatch_collision')

# Eight-bit blocks have a separate one-letter initial segment.
def name8(u):
    default=ordinary(u)
    if len(u)%8 not in (0,1) or u[-1]!='1':
        return default
    stub=len(u)%8==0
    v=u[1:]+('1' if stub else '')
    cells=[v[i:i+8] for i in range(0,len(v),8)]
    h=next((i for i,c in enumerate(cells) if int(c,2)),len(cells))
    history=[(h,h)]*3
    s=h
    marked=None
    for i in range(h,len(cells)):
        c=cells[i]
        if c[0]!=str(int(i==s)) or c[1]!='0' or c[6:] not in ('00','11'):
            return default
        if i==s:
            cmd=int(c[3:5],2)-1
            eta=int(c[5])
            if cmd==2 or (len(history)<6 and cmd!=0):
                return default
        elif c[3:6]!='000':
            return default
        if c[2]=='1':
            if marked is not None:
                return default
            marked=i
        if c[6:]=='11':
            if i==s or marked is None:
                return default
            S,V=history[-3]
            history.append((s,marked))
            s=i+1
            marked=None
    if len(history)==3 or s!=len(cells):
        return default
    if int(not stub)==eta:
        anchor=8*V+1
        offset=13+8*cmd+eta
    else:
        anchor=8*S+1
        offset=12-eta
    k=len(u)-anchor-offset
    check(0<=offset<=22 and 2<=k<len(u),'8_offset')
    return '0'*k

def tape8(eta,h=0,defect=0):
    u='0'*(1+8*h)
    ends=[]
    history=[(h,h)]*3
    for i,d in enumerate([0,0,0,1,0,0,-1]):
        s=(len(u)-1)//8
        S,V=history[-3]
        mark=s+(V-S)+d
        length=V+2+d+(defect if i==6 else 0)
        group=['0']*(8*length)
        group[0]='1'
        group[2+8*(mark-s)]='1'
        group[3:6]=format(d+1,'02b')+str(eta)
        group[-2:]=['1','1']
        u+=''.join(group)
        history.append((s,mark))
        ends.extend([(len(u)-1,8*(s if eta==0 else mark)+(2 if eta==0 else 4)),
                     (len(u),8*(mark if eta==0 else s)+(4 if eta==0 else 2))])
    return u,ends

def small_words(max_bits):
    for n in range(max_bits+1):
        for bits in product('01',repeat=n):
            yield ''.join(bits)

def inspect(u,name):
    # Equality of full strings, not just lengths. Count intersections later.
    chain=[name(u[:m]) for m in range(2,len(u)+1)]
    intervals=[(len(y),m) for m,y in enumerate(chain,2) if len(y)<m]
    return len(set(chain))==len(chain), intervals

def pairs(intervals,d=0):
    return sum(max(a+d,c+d)<min(b,e) for i,(a,b) in enumerate(intervals)
               for c,e in intervals[:i])

def critical(z):
    return len(z)>=2 and z.endswith('0')

def YB(y):
    return y.startswith('1') and not y.endswith('01')

def XL(x):
    return not ((x.startswith('0') and x[1:].endswith('0')) or
                (x.startswith('11') and YB(x[2:])))

def f(x):
    if x in ('','0'):
        return '1' if x else ''
    return '0'+x[1:]+'1' if x[0]=='1' else '1'+x[1:-1]+'1'

def beta(x):
    if x in ('','0','1','11'):
        return {'':'','0':'0','1':'00','11':'01'}[x]
    if x.startswith('0') and x.endswith('1'):
        return '000'+x[1:-1]
    if x.startswith('10'):
        return '001'+x[2:]
    if x.startswith('110'):
        return '010'+x[3:]
    if x.startswith('111') and x.endswith('01'):
        return '011'+x[3:-2]
    raise ValueError(x)

def undo(y):
    if len(y)<3:
        return {'':'','0':'0','00':'1','01':'11'}[y]
    a=y[3:]
    return ['0'+a+'1','10'+a,'110'+a,'111'+a+'01'][int(y[1:3],2)]

def original(x,y,name):
    if x.startswith('0') and y=='':
        return '0'
    if y.startswith('1') and y.count('1')>=2:
        z=y[1:y.rindex('1')]
        if x=='0'+z or (x.startswith('10') and not critical(z) and y.endswith('0')):
            return z
    if x.startswith('0') and y.startswith('0'):
        hits=[a+x[1:] for a in '01' if critical(a+x[1:]) and
              name((a+x[1:])[::-1])==y]
        check(len(hits)<=1,'same_tail')
        if hits:
            return hits[0]
    if (YB(y) and x=='11'+y) or (XL(x) and not YB(y)):
        return f(x)
    return (x if len(x)>=len(y) else y)+'1'

def exchange(u,name):
    # Independently perform the 2n edited rows of Section 8 using the full
    # product. Verify conservation of all three finite projections.
    before,after=[],[]
    n=len(u)
    for i in range(1,n+1):
        z=u[:i][::-1]
        zz=u[:i+1][::-1] if i<n else '0'
        new=name(u[:i+1]) if i<n else ''
        old='1'+z+'1'
        x=undo(new)
        check(XL(x) and beta(x)==new,'inverse')
        before.extend([('0'+z,old,z),(x,new,f(x))])
        after.extend([('0'+z,new,zz),(x,old,f(x))])
    for triples in [before,after]:
        for a,b,c in triples:
            check(original(a,b,name)==c,'true_edge')
    for j in range(3):
        pool={row[j] for row in before}
        check(len(pool)==2*n and pool=={row[j] for row in after},'projection')
    check(all(o[1]!=e[1] for o,e in zip(before,after)),'changed')

def check_base(x,read):
    if XL(x):
        y,z=beta(x),f(x)
    elif x.startswith('0'):
        y,z='1'+x[1:]+'1',x[1:]
    else:
        y,z=x[2:],f(x)
    check(original(x,y,read)==z,'base_edge')
    if z.endswith('0'):
        recovered='0'+z
    elif z=='':
        recovered=''
    elif z=='1':
        recovered='0'
    else:
        recovered='1'+z[1:-1] if z.startswith('0') else '0'+z[1:]
    check(recovered==x,'base_product_inverse')
    recovered=undo(y) if not y.startswith('1') else (
        '11'+y if YB(y) else '0'+y[1:-1])
    check(recovered==x,'base_right_inverse')

def prefix_tests(u,name):
    # A dual trigger commits at its first bit. A later wrong bit cannot
    # revoke that commitment. Test truncation and forbidden alternatives.
    first=u[:-1]
    check(len(name(first))<len(first),'early_trigger')
    check(name(first+'0')==ordinary(first+'0'),'bad_second_bit')
    check(name(first+'1')!=ordinary(first+'1'),'second_trigger')
    for j in range(1,len(u)-2):
        mutant=u[:j]+str(1-int(u[j]))+u[j+1:]
        # These complete examples have fixed syntax. For a mutation that
        # simply changes a legal code, accept either legal name shape.
        new=name(mutant)
        check(0<len(new)<=len(u) and new[0]=='0','single_flip_range')
        check(name(mutant[:-1]+'0')!=new,'siblings_mutated')

def main():
    checkB()
    actions16()
    for x in small_words(9):
        if XL(x):
            check(undo(beta(x))==x,'small_beta')
        for read in (name16,name8):
            check_base(x,read)
        for read in (nameB,name16,name8):
            check(read('0'+x+'0')!=read('0'+x+'1'),'short_siblings')
        # Check both directions, including the empty right input.
        if not x or x.startswith('0'):
            check(beta(undo(x))==x,'small_inverse')
    for read in (name16,name8):
        exchange('0',read)
        exchange('00000',read)
    for eta in (0,1):
        u=tape16(eta)
        ok,ints=inspect(u,name16)
        check(ok and len(u)==1792 and pairs(ints)==2,'comparison')
        if not eta:
            check(ints[-3:]==[(899,1344),(900,1791),(1349,1792)],'endpoints')
            check([pairs(ints,d) for d in range(441,445)]==[2,1,1,0],'threshold')
        prefix_tests(u,name16)
        exchange(u,name16)
        check(name16(tape16(eta,h=3))==ordinary(tape16(eta,h=3)),'insufficient_pad')
        for defect in [-1,1]:
            check(not inspect(tape16(eta,defect),name16)[0],'wrong_length_16')
        good,more=inspect(tape16(eta,extra=True),name16)
        check(good and pairs(more)==3,'extra_pair')
        for h in (0,1,3):
            u,ends=tape8(eta,h)
            ok,ints=inspect(u,name8)
            check(ok and ints==[(k,m) for m,k in ends],'eight_bit_readback')
            check(pairs(ints,8*h)==7,'seven_pairs')
            prefix_tests(u,name8)
            exchange(u,name8)
            for defect in [-1,1]:
                check(not inspect(tape8(eta,h,defect)[0],name8)[0],'wrong_length_8')
    print(json.dumps(dict(counts),sort_keys=True))

if __name__=='__main__':
    main()
