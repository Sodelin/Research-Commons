from fractions import Fraction as F
from random import Random

def sub(a,b):return (a[0]-b[0],a[1]-b[1])
def dot(a,b):return a[0]*b[0]+a[1]*b[1]
def det(a,b):return a[0]*b[1]-a[1]*b[0]
def rank(A):
 A=[list(map(F,r)) for r in A];i=0
 for j in range(len(A[0])):
  k=next((k for k in range(i,len(A)) if A[k][j]),None)
  if k is None:continue
  A[i],A[k]=A[k],A[i];pivot=A[i][j];A[i]=[x/pivot for x in A[i]]
  for k in range(i+1,len(A)):
   if A[k][j]:
    z=A[k][j];A[k]=[x-z*y for x,y in zip(A[k],A[i])]
  i+=1
 return i
def projected_moment(P,n,d):
 # Integrate the profile's affine pieces, with repeated endpoint handled exactly.
 a,b,c=sorted(dot(n,p) for p in P);h=2/(c-a)
 def integrate(s,t,m,q):return m*(t**(d+2)-s**(d+2))/(d+2)+q*(t**(d+1)-s**(d+1))/(d+1)
 return ((integrate(a,b,h/(b-a),-a*h/(b-a)) if b>a else 0)+
         (integrate(b,c,-h/(c-b),c*h/(c-b)) if c>b else 0))
def center(P):
 u=tuple(sum(p[i] for p in P)/3 for i in range(2))
 return [sub(p,u) for p in P]
def cubic(P):
 return (sum(x**3 for x,y in P),3*sum(x*x*y for x,y in P),
         3*sum(x*y*y for x,y in P),sum(y**3 for x,y in P))
rng=Random(1230);mom=rank_full=rank_comp=harm=hat=0
for _ in range(180):
 P=[(F(rng.randrange(-15,16)),F(rng.randrange(-15,16))) for j in range(3)]
 if det(sub(P[1],P[0]),sub(P[2],P[0]))==0:continue
 ties=[(a[1]-b[1],b[0]-a[0]) for a,b in zip(P,P[1:]+P[:1])]
 other=next((F(1),F(t)) for t in range(5) if all(det((1,t),z)!=0 for z in ties))
 for norms in [ [(F(1),F(t)) for t in range(4)],ties+[other]]:
  derivatives=[]
  for n in norms:
   z=[dot(n,p) for p in P]
   hs=[(j+1)*(j+2)*projected_moment(P,n,j)/2 for j in (1,2,3)]
   p1=hs[0];p2=2*hs[1]-p1*p1;p3=3*hs[2]-3*p1*hs[1]+p1**3
   assert [p1,p2,p3]==[sum(t**d for t in z) for d in (1,2,3)]
   mom+=3
   for d in (1,2,3):derivatives.append([d*t**(d-1)*n[k] for t in z for k in range(2)])
  assert rank(derivatives)==6;rank_full+=1
 C=center(P);a,b,c,d=cubic(C)
 Sxx=sum(x*x for x,y in C);Sxy=sum(x*y for x,y in C);Syy=sum(y*y for x,y in C)
 # Inverse covariance, with its nonzero denominator suppressed.
 assert 6*Syy*a-4*Sxy*b+2*Sxx*c==0
 assert 2*Syy*b-4*Sxy*c+6*Sxx*d==0
 harm+=1
 J=[]
 for i in range(3):
  for k in range(2):
   dx,dy=F(k==0),F(k==1)
   U=[((F(j==i)-F(1,3))*dx,(F(j==i)-F(1,3))*dy) for j in range(3)]
   X,Y=C[i]
   da=3*sum(x*x*u for (x,y),(u,v) in zip(C,U))
   db=3*sum(2*x*u*y+x*x*v for (x,y),(u,v) in zip(C,U))
   dc=3*sum(u*y*y+2*x*y*v for (x,y),(u,v) in zip(C,U))
   dd=3*sum(y*y*v for (x,y),(u,v) in zip(C,U))
   J.append([dx/3,dy/3,2*X*dx,X*dy+Y*dx,2*Y*dy,da-dc,db-dd])
 assert rank(list(zip(*J)))==6;rank_comp+=1
 for n in ties+[other]:
  a,b,c=sorted(dot(n,p) for p in P);m=(a+b)/2;h=(b-a)/2
  # Exact triangular cap mass; a=b endpoint tie included.
  mass=(m-a)**2/((b-a)*(c-a)) if b>a else F(0)
  assert h==2*(c-m)*mass/(1-2*mass)
  hat+=1
print(f'{mom} exact projection raw-to-power identities; {rank_full} full moment Jacobians, {rank_comp} seven-summary Jacobians and {harm} anisotropic harmonic identities; {hat} hat CDF identities')
