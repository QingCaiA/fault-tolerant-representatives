from itertools import product
import re

alphabet = "01#ABCDEFHJOQSWZ"
assert len(alphabet)==16
def words(letters,n): return [''.join(w) for w in product(letters,repeat=n)]
def special(z): return re.fullmatch('Z[01]+|C1+',z)!=None
def f(z): return re.fullmatch('F0*',z)!=None
def op(x,y):
    if f(x) and len(y)<len(x): return x
    if re.fullmatch('S0*',y):
        if re.fullmatch('O[01]+',x): return 'Z'+x[1:]
        if re.fullmatch('J1+',x): return 'C'+x[1:]
    if re.fullmatch('[AD][01]+',x) and ((x[0]=='A' and y=='B'+x[1:]) or (x[0]=='D' and y=='E'+x[1:])):
        return 'Z'+x[1:]
    if re.fullmatch('A[01]+',x) and y=='Q'+'1'*(len(x)-1): return 'C'+y[1:]
    if m:=re.fullmatch('H(.*)#0*',y):
        z=m.group(1)
        if not special(z): return z
    return ''

short = [w for j in range(3) for w in words(alphabet,j)]
def check(n,T):
    forced=['J'+'1'*n]+['O'+u for u in words('01',n)]+['D'+u for u in words('01',n) if u not in T]
    assert len(forced)==1+2**(n+1)-len(T)
    base=[(x,'HW'+x+'#','W'+x) for x in forced]
    for k in range(1,4):
        a=min(T) if k==n else '0'*k
        base += [('A'+a,'Q'+'1'*k,'C'+'1'*k), ('D'+a,'E'+a,'Z'+a)]
        base += [('A'+u,'B'+u,'Z'+u) for u in words('01',k) if u!=a]
    L,B,R = map(set,zip(*base))
    assert len(base)==len(L)==len(B)==len(R)
    unsetL=[x for x in short if x not in L and not f(x)]
    unsetR=[z for z in short if z not in R and not f(z)]
    assert all(not special(z) for z in unsetR)
    base += [(x,'H'+z+'#',z) for x,z in zip(unsetL,unsetR)]
    used={y for x,y,z in base}
    other=[y for y in short if y not in used]
    assert all(len(y)<=i for i,y in enumerate(other))
    assert other[9]=='F'
    base += [('F'+'0'*j,y,'F'+'0'*j) for j,y in enumerate(other)]
    for x,y,z in base:
        assert op(x,y)==z
    assert all(len(set(v))==len(base) for v in zip(*base))

samples=0
for n in range(1,4):
    for mask in range(1,2**(2**n)):
        T={u for i,u in enumerate(words('01',n)) if mask&(1<<i)}
        check(n,T)
        samples+=1
print("star finite tests",samples,"right F index",9,"edge",("F"+"0"*9,"F","F"+"0"*9))
