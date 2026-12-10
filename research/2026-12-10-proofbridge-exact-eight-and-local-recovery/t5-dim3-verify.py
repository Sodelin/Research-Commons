from fractions import Fraction as Q
from itertools import combinations
from collections import Counter
import sympy as S
from math import gcd,isqrt

u,v=S.symbols('u v')
def parse(line):
 a=list(map(int,line.split()));d=a[0]
 return a[1:8],a[8:15],a[15:22],[a[22+12*i:34+12*i]for i in range(d)]
def pts(K,p):
 F=[(S.S.Zero,S.S.Zero)]
 for i in range(1,7):
  F.append(tuple(sum(k[j]*b for k,b in zip(K,[1,u,v])) for j in [i-1,i+5]))
 G=[(F[i][0],F[p.index(i)][1])for i in range(7)]
 return F,G
def area(a,b,c):
 return (b[0]-a[0])*(c[1]-a[1])-(b[1]-a[1])*(c[0]-a[0])
def triangle(A,B):
 for a,b,c in combinations(A,3):
  s=area(a,b,c)
  if s and any(min(s*area(a,b,g),s*area(b,c,g),s*area(c,a,g))>=0 for g in B):return True
 return False
def univ_factor(poly,var):
 if not poly:return []
 return [tuple(map(int,S.Poly(f,var).clear_denoms()[1].primitive()[1].all_coeffs())) for f,k in S.factor_list(poly,var)[1]]
def isolation(ps):
 polys=[S.Poly.from_list(p,u) for p in ps]
 for bits in range(6,101,6):
  eps=S.Rational(1,2**bits)
  L=sorted((Q(a),Q(b)) for p in polys for (a,b),_ in p.intervals(eps=eps))
  if all(a[1]<b[0] for a,b in zip(L,L[1:])):return L
 raise RuntimeError('Projection critical roots failed to isolate.')
def sample(L):
 if not L:
  yield Q(0);return
 yield L[0][0]-1
 for a,b in zip(L,L[1:]): yield (a[1]+b[0])/2
 yield L[-1][1]+1
def zeros(C,B,A):
 if not A:
  if B:yield Q(-C,B)
  return
 D=B*B-4*A*C
 if D<0:return
 r=isqrt(D)
 if r*r==D:yield Q(-B-r,2*A);yield Q(-B+r,2*A);return
 g=gcd(A,B,C)*(1 if A>0 else -1)
 yield (A//g,B//g,C//g,-1); yield (A//g,B//g,C//g,1)
def isolated(r,bits):
 if isinstance(r,Q):return r,r
 A,B,C,s=r;D=B*B-4*A*C;h=1<<bits;x=isqrt(D*h*h)
 if s==1:return Q(-B*h+x,2*A*h),Q(-B*h+x+1,2*A*h)
 return Q(-B*h-x-1,2*A*h),Q(-B*h-x,2*A*h)
def isolate2(R):
 for bits in range(4,101,4):
  L=sorted(isolated(r,bits)for r in R)
  if all(a[1]<b[0]for a,b in zip(L,L[1:])):return L
 raise RuntimeError('Fiber critical roots failed to isolate.')
def pvt(q):
 p=S.Poly(q,v,u)
 terms=list(p.terms())
 return [(int(c),int(i),int(j))for (i,j),c in terms]
def at_u(T,x):
 co=[0,0,0];d=x.denominator;n=x.numerator
 for c,i,j in T:co[i]+=c*n**j*d**(2-j)
 return co
def at_uv(T,a,b):
 e=0;d=a.denominator;n=a.numerator;f=b.denominator;m=b.numerator
 for c,i,j in T:e+=c*n**j*d**(1-j)*m**i*f**(1-i)
 return e

line=open('t5-dim3-reps.txt').read().strip()
p1,p2,p3,K=parse(line)
F,G=pts(K,p1)
import json
cover=json.load(open('triangle-cover.json'))
need=[]
for picks,A,B in zip(cover,[F,G],[G,F]):
 for (i,j,k),g in picks:
  x,y,z=A[i],A[j],A[k];w=B[g]
  need.extend([area(x,y,z),area(x,y,w),area(y,z,w),area(z,x,w)])
P=set(S.Poly(f,u,v).primitive()[1].as_expr() for q in need for f,k in S.factor_list(q,u,v)[1])
P={-p if S.Poly(p,u,v).LC()<0 else p for p in P}
pu={f for p in P if not p.has(v) for f in univ_factor(p,u)}
V=sorted((p for p in P if p.has(v)),key=str)
for p in V:
 pu.update(univ_factor(S.Poly(p,v).LC(),u))
 pu.update(univ_factor(S.discriminant(p,v),u))
for p,q in combinations(V,2):
 r=S.resultant(p,q,v)
 assert r!=0
 pu.update(univ_factor(r,u))
pu={p if p[0]>0 else tuple(-x for x in p) for p in pu if len(p)>1}
L=isolation(pu)
print('factors',len(P),'v-factors',len(V),'projection polys',len(pu),'projection roots',len(L),flush=True)
VF=[pvt(x)for x in V]
FC=[tuple(pvt(x)for x in p)for p in F]
GC=[tuple(pvt(x)for x in p)for p in G]
def covered(A,B,C):
 for (i,j,k),l in C:
  x,y,z=A[i],A[j],A[k];w=B[l];s=area(x,y,z)
  if s and min(s*area(x,y,w),s*area(y,z,w),s*area(z,x,w))>=0:return True
 return False
stats=Counter()
for x in sample(L):
 R=set(r for p in VF for r in zeros(*at_u(p,x)))
 for y in sample(isolate2(R)):
  A=[tuple(at_uv(q,x,y)for q in p)for p in FC];B=[tuple(at_uv(q,x,y)for q in p)for p in GC]
  ans=(covered(A,B,cover[0]),covered(B,A,cover[1]))
  stats[ans]+=1
  if not all(ans):print('Countercell',x,y,ans,(triangle(A,B),triangle(B,A)),flush=True)
assert len(P)==19 and len(V)==16 and len(pu)==78 and len(L)==101
assert stats=={(True,True):2204}
print(stats,flush=True)
