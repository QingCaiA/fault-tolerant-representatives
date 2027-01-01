from fractions import Fraction as F
from math import lcm
B=F(401,500); beta=1-B; d=F(13,250); D=F(263,1000)
def poly(h,j,v,r,k):
 R=3*r; f=v+r; x=(k+D*j+f)/d
 A=B*(x-j)-f-R
 W=(B-h)*x+beta*j-f
 C=h*x+f-beta*j-R
 n=beta*D-d*h
 z=(1-h)/B
 E=(h+D)*v-n*j
 return n*(z*A-W)*C-W*(h-beta)*E
def cof(h):
 U=[[int(i==t) for i in range(4)] for t in range(4)]
 X=[poly(h,*v) for v in U]
 return X+[poly(h,*[a+b for a,b in zip(U[i],U[j])])-X[i]-X[j] for i in range(4) for j in range(i+1,4)]
def bern(l,r):
 y=[cof(l+(r-l)*i/3) for i in range(4)]
 a,b,c,d=y
 return [a,[(18*z-9*w+2*t-5*x)/6 for x,z,w,t in zip(*y)],[(18*w-9*z+2*x-5*t)/6 for x,z,w,t in zip(*y)],d]

def verify(lo,hi):
 z=bern(lo,hi)
 for x in z:
  assert min(*x[:4],*x[5:])>0
  assert min(x[0],x[1])+min(x[4],0)/2>0
 for t in [F(0),F(1,4),F(2,5),F(3,7),F(1)]:
  a=cof(lo+(hi-lo)*t)
  assert a==[w[0]*(1-t)**3+3*w[1]*t*(1-t)**2+3*w[2]*t*t*(1-t)+w[3]*t**3 for w in zip(*z)]
 print("PASS",B,d,D,lo,hi,"four quadratics",lcm(*(v.denominator for r in z for v in r)))

if __name__=='__main__':
 assert __debug__
 assert F(3,4)*(1-F(250,349))>=F(2127,10000)
 assert F(2127,10000)-(D-d)>=(B-F(4,5))/2
 verify(F(2,5),F(53,100))
 verify(F(53,100),F(7,10))
 x=F(30,53)
 B=F(159,200);beta=1-B;d=F(3,80);D=F(179,1000)
 r=x+1/(4*x)-F(1,4)
 u=r-F(9,20)
 H=r*(1-1/(4*u))
 assert B*x==F(9,20) and r==F(4819,6360) and u==F(1957,6360)
 assert H==F(1768573,12446520) and B-r<=d and H-(D-d)>=(d-B+r)/2
 assert F(11,25)<=1/(4*x)<=u/x<=F(11,20)
 verify(F(11,25),F(11,20))

 # Coefficients in the three linear inequalities before the quadratic.
 for B,d,D,hlo,hhi in [(F(401,500),F(13,250),F(263,1000),F(2,5),F(7,10)),(F(159,200),F(3,80),F(179,1000),F(11,25),F(11,20))]:
  beta=1-B
  for h in (hlo,hhi):
   z=(1-h)/B
   n=beta*D-d*h
   assert n>0 and h>beta
   assert (h+D)*(F(1,3)-F(8,1000)) >= 2*D/3+6*n/1000
   assert B*(D/d-1)>0 and B/d>4
   assert h*D/d>beta and h/d>2
   assert beta*D/d>1-h+beta and beta/d+1>4*z and beta/d>0
  print('PASS linear coefficients',hlo,hhi)
