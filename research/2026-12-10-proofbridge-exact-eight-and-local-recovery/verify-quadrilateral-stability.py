from fractions import Fraction as F
from math import comb
from random import Random
from itertools import combinations

S=[(1,0),(0,1),(2,1),(-1,2)]
def sub(a,b):return (a[0]-b[0],a[1]-b[1])
def dot(a,b):return a[0]*b[0]+a[1]*b[1]
def det(a,b):return a[0]*b[1]-a[1]*b[0]
def orient(a,b,c):return det(sub(b,a),sub(c,a))
def normal(e):return (-e[1],e[0])
def hull(X):
 def ch(L):
  out=[]
  for p in L:
   while len(out)>1 and orient(out[-2],out[-1],p)<=0:out.pop()
   out.append(p)
  return out
 X=sorted(set(X));return ch(X)[:-1]+ch(X[::-1])[:-1]
def rank(A):
 A=[list(map(F,r)) for r in A];i=0
 for j in range(len(A[0])):
  k=next((k for k in range(i,len(A)) if A[k][j]),None)
  if k is None:continue
  A[i],A[k]=A[k],A[i];p=A[i][j];A[i]=[z/p for z in A[i]]
  for k in range(i+1,len(A)):
   if A[k][j]:
    z=A[k][j];A[k]=[a-z*b for a,b in zip(A[k],A[i])]
  i+=1
 return i
def edge_d(P,n,d):
 out=[F(0)]*8
 for i,a in enumerate(P):
  j=(i+1)%4;b=P[j];e=sub(b,a);z=dot(n,a);v=dot(n,e)
  A=[comb(d,k)*z**(d-k)*v**k for k in range(d+1)]
  w0=sum(c*F(1,(k+1)*(k+2)) for k,c in enumerate(A))
  w1=sum(c*F(1,k+2) for k,c in enumerate(A))
  for m,t in enumerate((e[1],-e[0])):out[2*i+m]+=w0*t;out[2*j+m]+=w1*t
 return out
def fan(P,n,d):
 T=F(0)
 for i in (1,2):
  a,b,c=[dot(n,p) for p in (P[0],P[i],P[i+1])]
  H=sum(a**u*b**v*c**(d-u-v) for u in range(d+1) for v in range(d-u+1))
  T+=orient(P[0],P[i],P[i+1])*H/F((d+1)*(d+2))
 return T
def deval(fn):
 nodes=[-4,-3,-2,-1,1,2,3,4];ans=F(0)
 # Differentiate Lagrange basis at 0 exactly, degree ≤7.
 for u in nodes:
  poly=[F(1)]
  for v in nodes:
   if v==u:continue
   out=[F(0)]*(len(poly)+1)
   for j,c in enumerate(poly):out[j]-=c*F(v,u-v);out[j+1]+=c*F(1,u-v)
   poly=out
  ans+=poly[1]*fn(u)
 return ans
def bad(P):
 return sum(all(any(det(sub(b,a),s)==0 for s in S) for b in P if b!=a) for a in P)
def test(P,menu=S):
 A=[edge_d(P,normal(ray),d) for ray in menu for d in range(6)]
 return rank(A)

# Crucial worst permitted (two bad vertices), found on a bounded rational search.
nasty=None
O=(0,0);pool=[(t*a,t*b) for a,b in S for t in range(-5,6) if t]
for B in combinations(pool,3):
 P=hull([O,*B])
 if len(P)==4 and bad(P)==2:nasty=P;break
assert nasty is not None
print('two-bad fixture:',nasty)
rng=Random(1245);checks=0;dist={}
shapes=[nasty]
for _ in range(500):
 X=[(rng.randrange(-15,16),rng.randrange(-15,16)) for _ in range(4)]
 P=hull(X)
 if len(P)==4:shapes.append(P)
for P in shapes:
 assert bad(P)<=2
 assert test(P)==8
 dist[bad(P)]=dist.get(bad(P),0)+1
for P in shapes[:16]:
 for ray in S:
  n=normal(ray)
  for d in range(6):
   A=edge_d(P,n,d)
   for i in range(8):
    def f(t):
     Q=list(P);a=list(Q[i//2]);a[i%2]+=t;Q[i//2]=tuple(a)
     return fan(Q,n,d)
    assert A[i]==deval(f);checks+=1

Q=[(-1,-1),(1,-1),(1,1),(-1,1)]
H=[(1,0),(0,1),(1,1),(1,-1)]
assert test(Q,H)<8
for j in range(3,18):
 t=F(1,2**j);c=(1-t*t)/(1+t*t);s=2*t/(1+t*t)
 P=[(c*x-s*y,s*x+c*y) for x,y in Q]
 M=[(c*x+s*y,-s*x+c*y) for x,y in Q]
 assert set(P)!=set(M)
 assert all(fan(P,normal(ray),d)==fan(M,normal(ray),d) for ray in H for d in range(6))
print(f'{len(shapes)} exact full Jacobian ranks (bad vertex counts {dist}); {checks} independent polynomial/facet variation comparisons; 15 harmonic-menu equal-profile witnesses')
