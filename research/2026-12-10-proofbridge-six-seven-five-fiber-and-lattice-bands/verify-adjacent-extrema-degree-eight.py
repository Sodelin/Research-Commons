from fractions import Fraction as F
from itertools import combinations
from math import comb
from random import Random

# These are projective normals to the four fixed Gardner rays, in semicircle order.
N=((1,0),(2,1),(0,1),(-1,2))
PRIME=1000003
def dot(a,b):return a[0]*b[0]+a[1]*b[1]
def sub(a,b):return a[0]-b[0],a[1]-b[1]
def det(a,b):return a[0]*b[1]-a[1]*b[0]
def orient(a,b,c):return det(sub(b,a),sub(c,a))
def product(L):
 p=F(1)
 for z in L:p*=z
 return p
def widths(P,n):
 T=[(F(dot(n,x)),F(det(n,x))) for x in P];knots=sorted(x for x,y in T)
 H=[]
 for x in knots:
  ys=[a+(x-u)*(b-a)/(v-u) for (u,a),(v,b) in zip(T,T[1:]+T[:1]) if min(u,v)<=x<=max(u,v)]
  H.append(max(ys)-min(ys))
 s=[F(0)]+[(b-a)/(v-u) for a,b,u,v in zip(H,H[1:],knots,knots[1:])]+[F(0)]
 return dict(zip(knots,[b-a for a,b in zip(s,s[1:])]))
def cross(x):
 a,b,c,d=x
 return (c-a)*(d-b)/((d-a)*(c-b))
def jacrow(P,n,d):
 A=[0]*12
 for i,x in enumerate(P):
  j=(i+1)%6;y=P[j];e=sub(y,x);z=dot(n,x);v=dot(n,e)
  w=[comb(d,k)*pow(z,d-k,PRIME)%PRIME*pow(v,k,PRIME)%PRIME for k in range(d+1)]
  f=sum(a*pow((k+1)*(k+2),-1,PRIME) for k,a in enumerate(w))
  g=sum(a*pow(k+2,-1,PRIME) for k,a in enumerate(w))
  for k,u in enumerate((e[1],-e[0])):
   A[2*i+k]=(A[2*i+k]+u*f)%PRIME;A[2*j+k]=(A[2*j+k]+u*g)%PRIME
 return A
def rank(A):
 A=[x[:] for x in A];i=0
 for j in range(len(A[0])):
  k=next((k for k in range(i,len(A)) if A[k][j]),None)
  if k is None:continue
  A[k],A[i]=A[i],A[k];d=pow(A[i][j],-1,PRIME)
  for k in range(i+1,len(A)):
   if A[k][j]:
    f=A[k][j]*d%PRIME;A[k]=[(a-f*b)%PRIME for a,b in zip(A[k],A[i])]
  i+=1
 return i
def check(P):
 assert all(orient(*X)>0 for X in combinations(P,3))
 e=sub(P[1],P[0]);v=(-e[1],e[0])
 D=[orient(P[i-1],P[i],P[(i+1)%6]) for i in range(6)]
 ca=[]
 for n in N:
  x=[dot(n,p) for p in P]
  assert len(set(x))==6
  assert {x.index(min(x)),x.index(max(x))}=={0,1}
  c=widths(P,n)
  beta=[1/product((F(y)-z)**2 for z in x if z!=y) for y in x]
  from_residues=beta[0]*c[F(x[1])]/(beta[1]*c[F(x[0])])
  u=[F(y-x[0],x[1]-x[0]) for y in x]
  a=product(u[i]**(1 if i==5 else 2) for i in range(2,6))
  b=product((1-u[i])**(1 if i==2 else 2) for i in range(2,6))
  assert from_residues==F(D[1],D[0])*b/a
  # Compute Schwarzian numerator independently in the normalized projective parameter s.
  s=F(dot(n,v),dot(n,e))
  yy=[F(det(e,sub(p,P[0])),dot(e,e)) for p in P]
  atoms=[]
  for i in range(2,6):
   atoms += [(yy[i]/u[i],-1)]*(1 if i==5 else 2)
   atoms += [(yy[i]/(1-u[i]),1)]*(1 if i==2 else 2)
  A=sum(h for h,z in atoms);B=sum(z*h*h for h,z in atoms);C=sum(h**3 for h,z in atoms)
  lhs=A**4+3*B*B-4*A*C
  pairs=sum(6*(1+z*w)*a*a*b*b for (a,z),(b,w) in combinations(atoms,2))
  triples=sum(12*a*b*c*(a+b+c) for (a,z),(b,w),(c,q) in combinations(atoms,3))
  quads=sum(24*a*b*c*d for (a,z),(b,w),(c,q),(d,r) in combinations(atoms,4))
  assert lhs==pairs+triples+quads and lhs>0
  ca.append((s,from_residues))
 ca.sort()
 assert all(a[1]>b[1] for a,b in zip(ca,ca[1:])),ca
 assert cross([x for x,y in ca])!=cross([y for x,y in ca])
 assert rank([jacrow(P,n,d) for d in range(9) for n in N])==12
 return ca
def main():
 rng=Random(1400);shapes=[]
 for n in range(24):
  k=rng.randrange(1,4);AB=(1000*k,600*k);perp=(-3,5)
  l=[(0,0),AB]
  for j,h in [(4,2),(3,3),(2,3),(1,2)]:
   l.append((j*AB[0]//5+h*perp[0]+rng.randrange(-1,2),j*AB[1]//5+h*perp[1]+rng.randrange(-1,2)))
  if all(orient(*T)>0 for T in combinations(l,3)):shapes.append(l)
 for P in shapes:check(P)
 print('strict adjacent-extrema integer fixture',shapes[0])
 print(len(shapes),'degree-eight tangent ranks,',4*len(shapes),'exact ratio and Schwarzian numerator identities;',len(shapes),'exact cross-ratio mismatches')
if __name__=='__main__':main()
