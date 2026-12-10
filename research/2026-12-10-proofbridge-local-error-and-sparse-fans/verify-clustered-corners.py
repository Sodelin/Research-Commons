from fractions import Fraction as F
from random import Random

def clip(P,a,b,c):
 def val(z):return a*z[0]+b*z[1]-c
 out=[]
 for p,q in zip(P,P[1:]+P[:1]):
  u,v=val(p),val(q)
  if u<=0:out.append(p)
  if u*v<0:out.append(tuple(x+(y-x)*u/(u-v) for x,y in zip(p,q)))
 return out

def cut(corner,A,B):
 sx,sy=corner
 return F(sx,A),F(sy,B),1/F(A)+1/F(B)-1

def cuts(P,menu):
 for ab in menu:P=clip(P,*ab)
 return P

def area(P):
 return sum(a*d-b*c for (a,b),(c,d) in zip(P,P[1:]+P[:1]))/2

def sdiff(P,menu1,menu2):
 return area(cuts(P,menu1))+area(cuts(P,menu2))-2*area(cuts(P,menu1+menu2))

def coords(P,n):
 u,v=n;return [(u*x+v*y,-v*x+u*y) for x,y in P]

def xwidth(P,x):
 y=[b+(x-a)*(d-b)/(c-a)
     for (a,b),(c,d) in zip(P,P[1:]+P[:1]) if min(a,c)<x<max(a,c)]
 return max(y)-min(y) if y else F(0)

def discrepancy(P,Q,n,window=None):
 P,Q=coords(P,n),coords(Q,n)
 X={x for x,y in P+Q}
 if window:
  lo,hi=window;X={v for v in X if lo<v<hi}|{lo,hi}
 X=sorted(X);z=F(0)
 for a,b in zip(X,X[1:]):
  s=(2*a+b)/3;t=(a+2*b)/3
  d=xwidth(P,s)-xwidth(Q,s);e=xwidth(P,t)-xwidth(Q,t)
  u,v=2*d-e,2*e-d
  z+=(b-a)*((u*u+v*v)/(2*(abs(u)+abs(v))) if u*v<0 else (abs(u)+abs(v))/2)
 return z

ref=[(F(-1),F(-1)),(F(1),F(-1)),(F(1),F(1)),(F(-1),F(1))]
N=[(F(3,5),F(4,5)),(F(3,5),-F(4,5))]
rng=Random(1145);assigns=0
for _ in range(48):
 # Non-nested caps: first variant reaches farther down one edge, second farther down the other.
 a=[cut(v,F(rng.randrange(4,8),256),F(rng.randrange(1,4),256)) for v in ref]
 b=[cut(v,F(rng.randrange(1,4),256),F(rng.randrange(4,8),256)) for v in ref]
 K,L=cuts(ref,a),cuts(ref,b)
 sumL1=F(0)
 for i,v in enumerate(ref):
  for n in N:
   projections=[sum(u*w for u,w in zip(z,n)) for z in ref]
   x=projections[i]
   if min(projections)<x<max(projections):break
  patch=sdiff(ref,[a[i]],[b[i]])
  loc=discrepancy(K,L,n,(x-F(1,16),x+F(1,16)))
  assert loc==patch>0
  sumL1+=loc;assigns+=1
 assert sumL1==sdiff(ref,a,b)
 assert sumL1<=sum(discrepancy(K,L,n) for n in N)
checks=0
for j in range(5,40):
 h=F(1,2**j)
 K=cuts(ref,[cut((1,1),h,h)])
 for n in N:
  assert discrepancy(K,ref,n)==F(1,2)*h*h
  checks+=1
print(f'{assigns} exact corner/one-view identities in 48 non-nested polygon pairs; {checks} sharp-cap profile checks')
