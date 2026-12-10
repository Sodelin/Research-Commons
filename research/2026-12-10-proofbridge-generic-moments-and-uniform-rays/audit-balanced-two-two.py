"""Independent exact balance, rank and monotone-chain hull cross-check."""
from itertools import combinations, product
from functools import lru_cache
from collections import Counter
S=(1,-1,1,-1,-1,1,-1,1,1,-1,1,-1)
T=(0,)*8+(1,1,2,2)
edges=list(combinations(range(12),2))
bit={e:1<<i for i,e in enumerate(edges)}
forced=(((0,1),(6,7)),((1,2),(5,6)),((2,3),(4,5)))
def cross(a,b):
 return (a[1]*b[2]-a[2]*b[1],a[2]*b[0]-a[0]*b[2],a[0]*b[1]-a[1]*b[0])
@lru_cache(None)
def positive(E):
 E=tuple(e for e in E if any(e))
 if not E:return True
 f=E[0]
 for e in E[1:]:
  h=cross(f,e)
  if any(h):return (min(h)>0 or max(h)<0) and all(sum(a*b for a,b in zip(t,h))==0 for t in E)
 return min(f)<0<max(f)
def grow(U,R):
 if not U:
  yield ();return
 a,*rem=U
 for n in (1,2,3):
  for tail in combinations(rem,n):
   f=(a,)+tail
   if len({R[i] for i in f})<len(f) or abs(sum(S[i] for i in f))==len(f):continue
   for body in grow([i for i in rem if i not in tail],R):yield (f,)+body
def view(F,R):
 rem=[i for i in range(12) if all(i not in e for e in F)]
 for V in grow(rem,R):
  E=tuple(tuple(sum(S[i] for i in g if T[i]==j) for j in range(3)) for g in V)
  if positive(E):
   mask=sum(bit[e] for g in (*F,*V) for e in combinations(g,2))
   yield V,E,mask
out=[]
for r,s in combinations(range(4),2):
 R=(0,1,2,3)*2+(r,r,s,s)
 V=[list(view(F,R)) for F in forced]
 cnt=0
 for a,b,c in product(*V):
  if a[2]&b[2] or b[2]&c[2] or a[2]&c[2]:continue
  if positive(a[1]+b[1]+c[1]):
   out.append((r,s,[a[0],b[0],c[0]]));cnt+=1
 print((r,s),[len(g) for g in V],cnt)
print(len(out))

from pathlib import Path
import runpy
primary = runpy.run_path(str(Path(__file__).with_name('verify-balanced-two-two.py')))
expected = set(primary['systems']())
observed = {((0,1,2,3)*2+(p,p,q,q),*V) for p,q,V in out}
assert len(expected)==78 and observed==expected
print('The independently enumerated labeled topology set matches all 78 primary entries.')
from collections import Counter
import sympy as s
from itertools import combinations
from sympy.polys.matrices import DomainMatrix
t=s.Symbol("t")
J=s.symbols('a b c H g h k l')
a,b,c,H,*U=J
S=(1,-1,1,-1,-1,1,-1,1,1,-1,1,-1)
ims=out
def mat(r,q,V):
 xy=[0,a,a+b,a+b+c]
 X=xy*2+[xy[r]]*2+[xy[q]]*2
 Y=[H,H,H-b,H-b-t*c,0,-t*a,-t*a-b,-t*a-b]+U
 rows=[]
 for w,part in zip((0,1,t),V):
  P=[y+w*x for x,y in zip(X,Y)]
  for i,*js in part:
   for j in js:rows.append([s.expand(P[i]-P[j]).coeff(z) for z in J])
 return s.Matrix(rows),X,Y

def stable_minor(M):
 for k in (7,11,23):
  N=M.subs(t,k)
  cols=N.rref()[1]; rows=N.T.rref()[1]
  if len(cols)==8:break
 if len(cols)<8:
  cols=M.rref()[1]; rows=M.T.rref()[1]
 return len(cols),DomainMatrix.from_Matrix(M[list(rows),list(cols)]).det().as_expr()
def area(a,b,c):
 return (b[0]-a[0])*(c[1]-a[1])-(b[1]-a[1])*(c[0]-a[0])
def hull(P):
 L=sorted(P); Z=[]
 for Q in [L,L[::-1]]:
  H=[]
  for q in Q:
   while len(H)>1 and area(H[-2],H[-1],q)<=0:H.pop()
   H.append(q)
  Z.extend(H[:-1])
 return Z
def found(A,B):
 H=hull(A)
 assert len(H)>=3
 return any(all(area(x,y,p)>=0 for x,y in zip(H,H[1:]+H[:1])) for p in B)
count=Counter()
for i,(r,q,V) in enumerate(ims):
 M,X,Y=mat(r,q,V);_,D=stable_minor(M)
 for z in set(s.Poly(D,t).real_roots()):
  if z<=1:continue
  Q=M.subs(t,z);N=Q.nullspace()
  if len(N)!=1:continue
  vec=N[0]
  if not vec[0]:continue
  vec=vec/vec[0]; v=dict(zip(J,vec));v[t]=z
  x=[s.expand(w).subs(v) for w in X];y=[s.expand(w).subs(v) for w in Y]
  if not all(x[i]<x[i+1] for i in range(3)):continue
  if not all(y[i]>y[4+i] for i in range(4)):continue
  if not all(y[u+4]<y[j]<y[u] for j,u in ((8,r),(9,r),(10,q),(11,q))):continue
  if y[8]==y[9] or y[10]==y[11]:continue
  A=[(a,b)for a,b,sig in zip(x,y,S)if sig>0]
  B=[(a,b)for a,b,sig in zip(x,y,S)if sig<0]
  assert found(A,B) and found(B,A),(i,z,A,B)
  count[str(z)]+=1
assert count=={'2':24,'3':2,'3/2':2}
print('Independent monotone-chain hull replay:',count)
