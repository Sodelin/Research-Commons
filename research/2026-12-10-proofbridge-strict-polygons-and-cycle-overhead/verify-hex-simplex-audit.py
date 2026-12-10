from fractions import Fraction as F
from collections import Counter
import importlib
from pathlib import Path
import sys
B=importlib.import_module('hex-affine')

def simplex_moment_row(P,n,d):
  out=[0]*12
  for i in range(6):
   j=(i+1)%6;a=P[i];b=P[j]
   u=sum(m*x for m,x in zip(n,a));v=sum(m*x for m,x in zip(n,b))
   g=sum(u**k*v**(d-k) for k in range(d+1))
   gu=sum(k*u**(k-1)*v**(d-k) for k in range(1,d+1))
   gv=sum((d-k)*u**k*v**(d-k-1) for k in range(d))
   D=a[0]*b[1]-a[1]*b[0]
   for l in (0,1):
    out[2*i+l]+=((b[1],-b[0])[l]*g+D*gu*n[l])/((d+1)*(d+2))
    out[2*j+l]+=((-a[1],a[0])[l]*g+D*gv*n[l])/((d+1)*(d+2))
  return out
norm=[(-v,u) for u,v in B.S]
roots={(6145,0,16420,656):F(2,5),(6145,656,16420,0):F(1,2),
       (6145,16420,0,656):F(2), (0,6145,656,16420):F(-1,5)}
isolated=Counter();tested=set()
for line in (B.base/'hex-rank-survivors.txt').read_text().splitlines():
 first,*rest=map(int,line.split());mm=tuple(rest[:4])
 P,H=B.solve(mm,first)
 if P is None:continue
 if H is None:
  if not all(p[0]>0 for p in B.triplepolys(P,H)):continue
  shape=B.coords(P)
  J=[simplex_moment_row(shape,n,d) for d in range(10) for n in norm]
  assert all(row==B.d_boundary(shape,n,d) for row,(d,n) in zip(J,[(d,n) for d in range(10) for n in norm]))
  isolated[len(B.rref_n(J)[1])]+=1
 elif mm in roots:
  x=roots[mm];assert all(B.val(p,x)>0 for p in B.triplepolys(P,H));tested.add(mm)
  shape=B.coords([p+x*h for p,h in zip(P,H)])
  J=[simplex_moment_row(shape,n,d) for d in range(7) for n in norm]
  assert all(row==B.d_boundary(shape,n,d) for row,(d,n) in zip(J,[(d,n) for d in range(7) for n in norm]))
  r5=len(B.rref_n(J[:-4])[1]);r6=len(B.rref_n(J)[1]);assert (r5,r6)==(11,12)
  print('exception',x,'rank up to degree 5/6',r5,r6)
assert tested==set(roots) and isolated=={12:40}
print('isolated ranks',isolated)
