from fractions import Fraction as F
from itertools import combinations
from math import comb
from random import Random

BASE=((1,0),(0,1),(2,1),(-1,2),(1,1))
EXTRA=((1,-1),(1,3))
def orth(v):return (-v[1],v[0])
def dot(a,b):return a[0]*b[0]+a[1]*b[1]
def det(a,b):return a[0]*b[1]-a[1]*b[0]
def sub(a,b):return a[0]-b[0],a[1]-b[1]
def orient(a,b,c):return det(sub(b,a),sub(c,a))
def normals(P):return [orth(sub(b,a)) for a,b in zip(P,P[1:]+P[:1])]
def form_product(norms):
 g=[1]
 for a,b in norms:
  d=[0]*(len(g)+1)
  for k,c in enumerate(g):
   d[k]+=a*c;d[k+1]+=b*c
  g=d
 return g
def diff(g,r):
 a,b=r;m=len(g)-1
 return [a*(m-k)*g[k]+b*(k+1)*g[k+1] for k in range(m)]
def sym_witness(G,rays):
 f=[0]*(1<<len(G));f[0]=1
 for m in range(1,len(f)):
  k=m.bit_count()-1
  f[m]=sum(dot(G[k],rays[j])*f[m^(1<<j)] for j in range(len(G)) if m>>j&1)
 return f[-1]
def boundary(P,n,d):
 out=[F(0)]*12
 for i,a in enumerate(P):
  j=(i+1)%6;b=P[j];e=sub(b,a);z=dot(n,a);v=dot(n,e)
  A=[comb(d,k)*z**(d-k)*v**k for k in range(d+1)]
  h0=sum(F(w,(k+1)*(k+2)) for k,w in enumerate(A));h1=sum(F(w,k+2) for k,w in enumerate(A))
  for u,c in enumerate((e[1],-e[0])):
   out[2*i+u]+=h0*c;out[2*j+u]+=h1*c
 return out
def rank(A):
 A=[list(map(F,r)) for r in A];i=0
 for j in range(len(A[0])):
  k=next((k for k in range(i,len(A)) if A[k][j]),None)
  if k is None:continue
  A[k],A[i]=A[i],A[k];d=A[i][j];A[i]=[v/d for v in A[i]]
  for k in range(i+1,len(A)):
   if A[k][j]:
    d=A[k][j];A[k]=[a-d*b for a,b in zip(A[k],A[i])]
  i+=1
 return i
def hull(P):
 def ch(Q):
  a=[]
  for x in Q:
   while len(a)>1 and orient(a[-2],a[-1],x)<=0:a.pop()
   a.append(x)
  return a
 P=sorted(set(P));return ch(P)[:-1]+ch(P[::-1])[:-1]
def build(P,extra):
 rr=[boundary(P,orth(r),d) for r in BASE[:4] for d in range(7)]
 rr+=[boundary(P,orth(BASE[4]),d) for d in (4,5,6)]
 rr+=[boundary(P,orth(extra),d) for d in (5,6)]
 return rr
def main():
 rng=Random(1330)
 # First is the actual strict low-order null fixture scaled by 5, second is a nonpeeling fixture.
 shapes=[[(0,0),(5,0),(9,2),(8,4),(3,4),(-1,2)],[(0,0),(5,0),(13,4),(10,10),(0,10),(-2,4)]]
 for i in range(140):
  Q=hull([(rng.randrange(-25,26),rng.randrange(-25,26)) for k in range(12)])
  if len(Q)==6:shapes.append(Q)
 cnt=[0,0];deg0=0;forms=0
 for P in shapes:
  assert all(orient(*q)>0 for q in combinations(P,3))
  G=normals(P);b=form_product(G)
  for r in BASE:b=diff(b,r)
  assert any(b)
  check=[dot(b,e) for e in EXTRA]
  for e,a in zip(EXTRA,check):assert a==sym_witness(G,BASE+(e,))
  forms+=2
  i=max(range(2),key=lambda i:abs(check[i]));cnt[i]+=1
  assert check[i]!=0 and rank(build(P,EXTRA[i]))==12
  if rank([boundary(P,orth(r),d) for r in BASE[:4] for d in range(6)])<12:deg0+=1
 print(f'{len(shapes)} strict rational hexagons; {forms} exact permanent vs directional-product identities; selected rays {cnt}; all selected degree-six Jacobians rank 12')
 print(f'{deg0} fixtures deficient through degree five for original four directions')
 # Explicit rejected choice: set sixth ray along the kernel of the linear D G6.
 P=shapes[0];G=normals(P);b=form_product(G)
 for r in BASE:b=diff(b,r)
 bad=orth(b)
 assert all(det(bad,r)!=0 for r in BASE)
 assert sym_witness(G,BASE+(bad,))==0
 print('non-time-varying fixture has unique bad final projective ray parallel to',bad,'(relative to these five fixed base rays)')
if __name__=='__main__':main()
