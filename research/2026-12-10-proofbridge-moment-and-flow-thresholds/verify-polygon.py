from fractions import Fraction as F
from itertools import combinations
from math import comb
from functools import lru_cache

def conv(a,b):
 c=[F(0)]*(len(a)+len(b)-1)
 for i,x in enumerate(a):
  for j,y in enumerate(b):c[i+j]+=x*y
 return c
def stepint(p,a,b):
 return sum(c*(b**(i+1)-a**(i+1))/F(i+1) for i,c in enumerate(p))
def det(A):
 A=[list(v) for v in A];d=F(1)
 for i in range(len(A)):
  z=next((z for z in range(i,len(A)) if A[z][i]),None)
  if z is None:return F(0)
  if z!=i:A[i],A[z]=A[z],A[i];d=-d
  t=A[i][i];d*=t
  for j in range(i+1,len(A)):
   if A[j][i]:
    w=A[j][i]/t
    A[j]=[u-w*v for u,v in zip(A[j],A[i])]
 return d
@lru_cache(None)
def moment_row(N,j,q):
 # Integral against each of 1, x, (x-i)_+, i=1,...,N-2.
 # P0 is 0<=y<=f(x), upper knots f(i)=i(N-1-i).
 ans=[F(0)]*N
 for u in range(N-1):
  v=u+1;y0=u*(N-1-u);y1=v*(N-1-v)
  f=[F(y0-u*(y1-y0)),F(y1-y0)]
  p=f[:]
  for h in range(j+1):
   weighted=[F(0)]*(j-h)+[z*comb(j,h)*q**h/(h+1) for z in p]
   ans[0]+=stepint(weighted,u,v)
   ans[1]+=stepint([F(0)]+weighted,u,v)
   for i in range(1,u+1):
    ans[i+1]+=stepint(conv(weighted,[-F(i),F(1)]),u,v)
   p=conv(p,f)
 return tuple(ans)
ranks=pair_branches=0
for N in range(3,9):
 for r in range(N-1):
  for J in combinations(range(1,N-1),r):
   cols=(0,1)+tuple(1+j for j in J)
   for q in [F(0),F(1,1<<20),-F(1,1<<20)]:
    B=[[moment_row(N,j,q)[c] for c in cols] for j in range(r+2)]
    assert det(B)!=0
    ranks+=1
    A=B[:-1]
    w=[(-1)**c*det([row[:c]+row[c+1:] for row in A]) for c in range(r+2)]
    assert any(w) and all(sum(x*y for x,y in zip(row,w))==0 for row in A)
    if r:
     assert all(x!=0 for x in w[2:]) and all(x*y<0 for x,y in zip(w[2:],w[3:]))
     assert max(sum(x>0 for x in w[2:]),sum(x<0 for x in w[2:]))==(r+1)//2
    pair_branches+=1
print(f'{ranks} exact square-rank and {pair_branches} sharpness-kernel checks: N=3..8, all knot subsets, q=0 and +/−2^-20')
