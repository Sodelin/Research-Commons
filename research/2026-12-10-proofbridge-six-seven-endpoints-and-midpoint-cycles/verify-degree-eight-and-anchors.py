from fractions import Fraction as F
from itertools import combinations, product
from math import comb
from random import Random
P=1000003
# Four projective normals in cyclic order, signs chosen in one semicircle.
NORMS=[(1,0),(2,1),(0,1),(-1,2)]
def det(a,b):return a[0]*b[1]-a[1]*b[0]
def dot(a,b):return a[0]*b[0]+a[1]*b[1]
def sub(a,b):return a[0]-b[0],a[1]-b[1]
def orient(a,b,c):return det(sub(b,a),sub(c,a))
def hull(X):
 def h(S):
  a=[]
  for p in S:
   while len(a)>1 and orient(a[-2],a[-1],p)<=0:a.pop()
   a.append(p)
  return a
 X=sorted(set(X));return h(X)[:-1]+h(X[::-1])[:-1]
def rank(A):
 A=[[v%P for v in r] for r in A];j=0
 for c in range(len(A[0])):
  k=next((k for k in range(j,len(A)) if A[k][c]),None)
  if k is None:continue
  A[j],A[k]=A[k],A[j];q=pow(A[j][c],-1,P)
  for b in range(j+1,len(A)):
   if A[b][c]:
    w=A[b][c]*q%P;A[b]=[(x-w*y)%P for x,y in zip(A[b],A[j])]
  j+=1
 return j
def grow(X,n,d):
 # Return residues of exact edge derivative integrals, edges oriented CCW.
 out=[0]*12
 for i,a in enumerate(X):
  j=(i+1)%6;b=X[j];e=sub(b,a);u=dot(n,a);v=dot(n,e)
  coeff=[comb(d,k)*pow(u,d-k,P)%P*pow(v,k,P)%P for k in range(d+1)]
  w0=sum(q*pow((k+1)*(k+2),-1,P) for k,q in enumerate(coeff))
  w1=sum(q*pow(k+2,-1,P) for k,q in enumerate(coeff))
  for k,t in enumerate((e[1],-e[0])):
   out[2*i+k]=(out[2*i+k]+t*w0)%P;out[2*j+k]=(out[2*j+k]+t*w1)%P
 return out
def profiles(X):return [[dot(n,p) for p in X] for n in NORMS]
def extrema_change(T):
 if any(len(set(t))!=6 for t in T):return False
 E=[{t.index(min(t)),t.index(max(t))} for t in T]
 return all(E[i]!=E[(i+1)%4] for i in range(4))
def sign_certificate(T):
 if any(len(set(t))!=6 for t in T):return False
 E=[{t.index(min(t)),t.index(max(t))} for t in T]
 if any(a==b==c for a,b,c in combinations(E,3)):return False
 U=set(range(6))
 for q in product((False,True),repeat=3):
  s=(False,)+q+(True,)
  es=E+[E[0]]
  Ff=[(e^f) if s[i]==s[i+1] else U-(e^f) for i,(e,f) in enumerate(zip(es,es[1:]))]
  if all(sum(v in g for g in Ff)==1 for v in U):return False
 return True
def collided_singles(T):
 can=[{i for i,v in enumerate(t) if t.count(v)==1} for t in T if len(set(t))<6]
 return any(a&b for a,b in combinations(can,2))
def hermite_witness(t):
 t=sorted(map(F,t))
 b=[1/prod((x-y)**2 for y in t if x!=y) for x in t]
 a=[-2*w*sum(1/(x-y) for y in t if x!=y) for x,w in zip(t,b)]
 intervals=[]
 for i,(u,v) in enumerate(zip(t,t[1:])):
  m=sum(a[:i+1]);q=-sum(c*x+w for c,x,w in zip(a[:i+1],t[:i+1],b[:i+1]))
  assert m*u+q<0 and m*v+q>0
  intervals.append((u,v,m,q))
 assert sum(a)==sum(c*x+w for c,x,w in zip(a,t,b))==0
 for d in range(9):assert sum(m*(v**(d+2)-u**(d+2))/(d+2)+q*(v**(d+1)-u**(d+1))/(d+1) for u,v,m,q in intervals)==0
 return True
def prod(L):
 p=1
 for v in L:p*=v
 return p
def main():
 rng=Random(1345)
 Xs=[[(0,0),(5,0),(9,2),(8,4),(3,4),(-1,2)],[(0,0),(5,0),(13,4),(10,10),(0,10),(-2,4)]]
 ct=0;first_ext=first_coll=first_extra=None;hexes=0;anchors=0;ext=coll=cert=0
 while len(Xs)<64:
  Q=hull([(rng.randrange(-22,23),rng.randrange(-22,23)) for _ in range(12)])
  if len(Q)==6:Xs.append(Q)
 for Q in Xs:
  assert all(orient(*a)>0 for a in combinations(Q,3))
  T=profiles(Q)
  # First N moments by degree-first to truncate without rebuilding.
  A=[grow(Q,n,d) for d in range(9) for n in NORMS]
  for k in (1,2,3):
   for ids in combinations(range(6),k):
    keep=[i for i in range(12) if i//2 not in ids]
    assert rank([[r[j] for j in keep] for r in A[:4*(10-k)]])==12-2*k
    anchors+=1
  if extrema_change(T):
   ext+=1
   if first_ext is None:first_ext=Q
   assert rank(A)==12
   for t in T:ct+=hermite_witness(t)
  if sign_certificate(T):
   cert+=1
   assert rank(A)==12
   if not extrema_change(T) and first_extra is None:first_extra=Q
  if collided_singles(T):
   coll+=1
   if first_coll is None:first_coll=Q
   assert rank(A)==12
 print('transverse-extrema witness',first_ext)
 print('collided singleton witness',first_coll)
 print('stronger sign-certificate witness',first_extra)
 print(len(Xs),'strict rational hexagons;',anchors,'pinned tangent-rank checks;',ext,'transverse-extrema fixtures;',cert,'general sign-certificate fixtures;',coll,'common-singleton collision fixtures;',ct,'explicit Hermite sign extremizer checks')
 assert ext and coll
 W=[(-21,-6),(-15,-20),(19,-14),(22,-6),(19,21),(-1,14)]
 assert all(orient(*a)>0 for a in combinations(W,3))
 ws=profiles(W)
 assert len(set(ws[0]))==len(set(ws[2]))==5
 assert {j for j,x in enumerate(ws[0]) if ws[0].count(x)==2}=={2,4}
 assert {j for j,x in enumerate(ws[2]) if ws[2].count(x)==2}=={0,3}
 assert rank([grow(W,n,d) for d in range(8) for n in NORMS])==12
 print('unanchored interior-double-tie fixture: exact full rank through degree seven')
if __name__=='__main__':main()
