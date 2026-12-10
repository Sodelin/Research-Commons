from fractions import Fraction as F
from itertools import combinations
from random import Random

def sub(a,b):return (a[0]-b[0],a[1]-b[1])
def dot(a,b):return a[0]*b[0]+a[1]*b[1]
def det(a,b):return a[0]*b[1]-a[1]*b[0]
def orient(a,b,c):return det(sub(b,a),sub(c,a))
def hull(P):
 def ch(P):
  out=[]
  for p in P:
   while len(out)>1 and orient(out[-2],out[-1],p)<=0:out.pop()
   out.append(p)
  return out
 P=sorted(set(P));return ch(P)[:-1]+ch(P[::-1])[:-1]
def edges(P):return zip(P,P[1:]+P[:1])
def hull_chart(P,X):
 return all(all(orient(a,b,p)>0 for p in P if p not in (a,b)) and all(orient(a,b,p)>=0 for p in X) for a,b in edges(P))
def moments(P,n,d):
 z=[dot(n,p) for p in P];T=F(0)
 for i in range(1,len(P)-1):
  t=sum(z[0]**a*z[i]**b*z[i+1]**(d-a-b) for a in range(d+1) for b in range(d-a+1))
  T+=orient(P[0],P[i],P[i+1])*t/F((d+1)*(d+2))
 return T
def cells(P,n):
 S=[(dot(n,p),det(n,p)) for p in P];xs=sorted({x for x,y in S});out=[]
 for a,b in zip(xs,xs[1:]):
  t=(a+b)/2;sol=[]
  for (u,v),(x,y) in edges(S):
   if min(u,x)<t<max(u,x):
    m=(y-v)/(x-u);c=v-m*u;sol.append((m*t+c,m,c))
  _,ml,cl=min(sol);_,mu,cu=max(sol)
  out.append((a,b,(mu-ml)/dot(n,n),(cu-cl)/dot(n,n)))
 return out
def projected_moment(P,n,d):
 return sum(m*(b**(d+2)-a**(d+2))/(d+2)+c*(b**(d+1)-a**(d+1))/(d+1) for a,b,m,c in cells(P,n))
def exact_profile_equal(P,Q,n):
 X=sorted({dot(n,p) for p in P+Q});F1,F2=cells(P,n),cells(Q,n)
 for a,b in zip(X,X[1:]):
  for x in ((a+b)/2,(a+2*b)/3):
   y1=sum(m*x+c for u,v,m,c in F1 if u<x<v)
   y2=sum(m*x+c for u,v,m,c in F2 if u<x<v)
   if y1!=y2:return False
 return True
def dist2(p,P):
 if all(orient(a,b,p)>=0 for a,b in edges(P)):return F(0)
 ds=[]
 for a,b in edges(P):
  v=sub(b,a);w=sub(p,a);t=max(F(0),min(F(1),dot(v,w)/dot(v,v)))
  delta=tuple(x-t*y for x,y in zip(w,v));ds.append(dot(delta,delta))
 return min(ds)
def threshold(p,P,y,strict=False):
 rel=(lambda z,w:z<w) if strict else (lambda z,w:z<=w)
 if y<0:return False
 if all(orient(a,b,p)>=0 for a,b in edges(P)):return rel(F(0),y)
 for a,b in edges(P):
  v=sub(b,a);w=sub(p,a);z=dot(v,w);l=dot(v,v)
  if z<=0 and rel(dot(w,w),y):return True
  if z>=l and rel(dot(sub(p,b),sub(p,b)),y):return True
  if 0<=z<=l and rel(det(v,w)**2,y*l):return True
 return False
rays=[(F(1),F(0)),(F(0),F(1)),(F(2),F(1)),(F(-1),F(2))]
norm=lambda u:(-u[1],u[0])
rng=Random(1215);ms=ds=hs=0
for _ in range(50):
 X=[(F(rng.randrange(-15,16)),F(rng.randrange(-15,16))) for _ in range(14)]
 P=hull(X);assert hull_chart(P,X+P[:2])
 for ray in rays:
  n=norm(ray)
  for d in range(2*len(P)):assert moments(P,n,d)==projected_moment(P,n,d);ms+=1
 Y=[(F(rng.randrange(-15,16)),F(rng.randrange(-15,16))) for _ in range(10)]
 Q=hull(Y);assert hull_chart(Q,Y+Q[:2])
 checks=[(p,Q) for p in X]+[(q,P) for q in Y]
 D=max(dist2(p,U) for p,U in checks)
 for p,U in checks:
  h=dist2(p,U)
  for y in (h-F(1,100),h,h+F(1,100)):
   assert threshold(p,U,y)==(h<=y) and threshold(p,U,y,True)==(h<y);ds+=1
 assert all(threshold(p,U,D) for p,U in checks) and not all(threshold(p,U,D,True) for p,U in checks);hs+=1
for i in range(4):
 u,v,w=[ray for j,ray in enumerate(rays) if j!=i]
 al=det(w,v)/det(u,v);be=det(u,w)/det(u,v)
 P=hull([(-al*u[0],-al*u[1]),(-be*v[0],-be*v[1]),w]);Q=hull([(-x,-y) for x,y in P])
 assert P!=Q
 assert all(exact_profile_equal(P,Q,norm(ray)) for j,ray in enumerate(rays) if j!=i)
 assert not exact_profile_equal(P,Q,norm(rays[i]))
print(f'{ms} exact fan/profile moments, {ds} point-distance threshold checks, {hs} Hausdorff graph checks, 4 exact dropped-direction triangle obstructions')
def essential_switches(P,Q,n):
 c1,c2=cells(P,n),cells(Q,n);X=sorted({dot(n,p) for p in P+Q});signs=[]
 for a,b in zip(X,X[1:]):
  t=(a+b)/2
  A=[(m,c) for u,v,m,c in c1 if u<t<v]
  B=[(m,c) for u,v,m,c in c2 if u<t<v]
  m,c=A[0] if A else (F(0),F(0))
  if B:m-=B[0][0];c-=B[0][1]
  signs.extend((x>0)-(x<0) for x in (m*a+c,m*b+c) if x)
 return sum(a!=b for a,b in zip(signs,signs[1:])),len(X)-1
sw=0
for _ in range(120):
 P,Q=[hull([(F(rng.randrange(-5,6)),F(rng.randrange(-5,6))) for j in range(12)]) for _ in range(2)]
 for n in map(norm,rays):
  s,m=essential_switches(P,Q,n)
  v=sum(dot(n,a)==dot(n,b) for U in (P,Q) for a,b in edges(U))
  # If profiles agree identically and very few levels remain, trivial s=0.
  assert s<=max(0,m+v-2)<=len(P)+len(Q)-3
  sw+=1
print(f'{sw} exact essential sign-switch bound checks')
