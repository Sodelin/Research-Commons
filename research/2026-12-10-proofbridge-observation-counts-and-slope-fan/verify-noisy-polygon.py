from fractions import Fraction as F
from random import Random
def ori(a,b,c):
 return (b[0]-a[0])*(c[1]-a[1])-(b[1]-a[1])*(c[0]-a[0])
def hull(P):
 def chain(pts):
  s=[]
  for v in pts:
   while len(s)>1 and ori(s[-2],s[-1],v)<=0:s.pop()
   s.append(v)
  return s
 P=sorted(set(P));return chain(P)[:-1]+chain(P[::-1])[:-1]
def edges(P):return zip(P,P[1:]+P[:1])
def width(P,x):
 ys=[y+(x-u)*(z-y)/(v-u) for (u,y),(v,z) in edges(P) if min(u,v)<=x<=max(u,v)]
 return max(ys)-min(ys) if ys else F(0)
def knots(P):
 X=sorted(x for x,y in P);W=[width(P,x) for x in X]
 slopes=[F(0)]+[(q-p)/(v-u) for p,q,u,v in zip(W,W[1:],X,X[1:])]+[F(0)]
 return dict(zip(X,(v-u for u,v in zip(slopes,slopes[1:]))))
def view(P,q):
 return [(x+q*y,y) for x,y in P]
def profile_distance(P,Q):
 xs=sorted({x for x,y in P+Q});v=[width(P,x)-width(Q,x) for x in xs]
 ans=F(0)
 for x,y,a,b in zip(xs,xs[1:],v,v[1:]):
  if a*b<0:ans+=(y-x)*(a*a+b*b)/(2*(abs(a)+abs(b)))
  else:ans+=(y-x)*(abs(a)+abs(b))/2
 return ans
rng=Random(630);n=0;tests=0
for _ in range(500):
 P=hull([(F(rng.randrange(-20,21)),F(rng.randrange(-20,21))) for _ in range(16)])
 X=sorted({x for x,y in P})
 if len(X)!=len(P) or len(X)<3:continue
 d=min(y-x for x,y in zip(X,X[1:]));R=max(abs(t) for p in P for t in p)
 for q in (d/(32*R),-d/(32*R)):
  f=knots(P);g=knots(view(P,q))
  for i,v in enumerate(P):
   x,y=v;a,b=P[i-1],P[(i+1)%len(P)]
   s=(a[1]-y)/(a[0]-x);t=(b[1]-y)/(b[0]-x)
   assert g[x+q*y]==f[x]/((1+q*s)*(1+q*t))
   tests+=1
 n+=1
P=[(F(0),F(0)),(F(4),F(1)),(F(1),F(3))]
checks=0
for j in range(2,33):
 h=F(1,2**j)
 A=(4-F(8,9)*h,1-F(2,9)*h);B=(4-F(3,2)*h,1+h)
 Q=[P[0],A,B,P[2]]
 assert A[0]-B[0]==F(11,18)*h
 for q in [F(0),F(1,64),-F(1,64),F(1,8),-F(1,8),F(2)]:
  assert profile_distance(view(P,q),view(Q,q))==F(11,18)*h*h
  checks+=1
weak=0
for j in range(3,61):
 t=F(1,2**j)
 P=[(F(0),F(0)),(F(4),F(0)),(F(3),F(1)),(F(1),F(1,3)+t)]
 # Exact prior-profile fiber carries shifted upper x=3 so its hinge curvature is retained.
 Q=[(F(0),F(0)),(F(1),-F(9,8)*t),(F(4),F(0)),(F(3),F(1)-F(3,8)*t)]
 assert all(ori(r,s,v)>0 for r,s,v in zip(Q,Q[1:]+Q[:1],Q[2:]+Q[:2]))
 assert profile_distance(P,Q)==0
 assert abs(knots(P)[F(1)])==F(3,2)*t
 weak+=1
print(f'{n} rational polygons, {tests} exact slope-jump transport identities, {checks} exact clipped-profile L1 checks, {weak} same-width arbitrarily weak-kink pairs')
