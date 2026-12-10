from fractions import Fraction as F
from random import Random
from math import comb,factorial

def orient(a,b,c):return (b[0]-a[0])*(c[1]-a[1])-(b[1]-a[1])*(c[0]-a[0])
def hull(P):
 def ch(pts):
  r=[]
  for p in pts:
   while len(r)>1 and orient(r[-2],r[-1],p)<=0:r.pop()
   r.append(p)
  return r
 P=sorted(set(P));return ch(P)[:-1]+ch(P[::-1])[:-1]
def edges(P):return zip(P,P[1:]+P[:1])
def raw(P,a,b):
 A=F(0)
 for (x,y),(u,v) in edges(P):
  det=x*v-y*u
  for i in range(a+1):
   for j in range(b+1):
    A+=det*comb(a,i)*comb(b,j)*x**i*u**(a-i)*y**j*v**(b-j)*F(factorial(i+j)*factorial(a+b-i-j),factorial(a+b+2))
 return A
def project(P,q):return [(x+q*y,y) for x,y in P]
def g_moment(P,j):
 xs=sorted({x for x,y in P});out=F(0)
 for a,b in zip(xs,xs[1:]):
  h=(a+b)/2
  seg=[]
  for (x,y),(u,v) in edges(P):
   if min(x,u)<h<max(x,u):
    m=(v-y)/(u-x);c=y-m*x;seg.append((c+m*h,c,m))
  _,cl,ml=min(seg);_,cu,mu=max(seg)
  poly=[(cu*cu-cl*cl)/2,cu*mu-cl*ml,(mu*mu-ml*ml)/2]
  out+=sum(z*(b**(j+i+1)-a**(j+i+1))/(j+i+1) for i,z in enumerate(poly))
 return out
def polymul(A,B):
 C=[F(0)]*(len(A)+len(B)-1)
 for i,a in enumerate(A):
  for j,b in enumerate(B):C[i+j]+=a*b
 return C
def interpolate(nodes,vals):
 S=[F(0)]*len(nodes)
 for i,(u,v) in enumerate(zip(nodes,vals)):
  P=[v]
  for j,w in enumerate(nodes):
   if i!=j:P=polymul(P,[-w/(u-w),F(1)/(u-w)])
  S=[a+b for a,b in zip(S,P)]
 return S
rng=Random(1200);n=0;direct=angular=fd=0
for _ in range(48):
 P=hull([(F(rng.randrange(-12,13)),F(rng.randrange(-12,13))) for _ in range(12)])
 if len(P)<3:continue
 for j in range(7):
  d=j+1;B=[comb(d,m)*raw(P,d-m,m) for m in range(d+1)]
  assert g_moment(P,j)==B[1]/d
  direct+=1
  nodes=[F(i,11) for i in range(d+1)]
  vals=[raw(project(P,q),d,0) for q in nodes]
  assert interpolate(nodes,vals)==B
  angular+=1
  q=F(1,256);cp=raw(project(P,q),d,0);cm=raw(project(P,-q),d,0);base=raw(P,d,0)
  assert (cp-base)/(d*q)-B[1]/d==sum(B[m]*q**(m-1)/d for m in range(2,d+1))
  assert (cp-cm)/(2*d*q)-B[1]/d==sum(B[m]*q**(m-1)/d for m in range(3,d+1,2))
  fd+=2
 n+=1
ivs=[(F(a,4),F(b,4)) for a in range(-8,9) for b in range(a,9)]
for a,b in ivs:
 for c,d in ivs:
  f,e=b-a,d-c
  z,w=(a+b)/2,(c+d)/2
  g,h=f*z,e*w
  sym=f+e-2*max(F(0),min(b,d)-max(a,c))
  assert sym<=abs(f-e)+2*min(f,e,abs(z-w))
  assert min(f,e)*abs(z-w)<=abs(g-h)+2*abs(f-e)
print(f'{n} polygons: {direct} exact slice/mixed-moment checks; {angular} angular interpolations; {fd} finite-difference identities; {len(ivs)**2} vertical interval pairs')
