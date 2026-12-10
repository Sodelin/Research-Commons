from fractions import Fraction as F
from math import comb
from itertools import combinations
from pathlib import Path
# Constants in the theorem; normals are perpendicular to the four Gardner rays.
N=((0,1),(-1,0),(-1,2),(-2,-1))
PRIME=1000003
def dot(a,b):return a[0]*b[0]+a[1]*b[1]
def orient(a,b,c):return (b[0]-a[0])*(c[1]-a[1])-(b[1]-a[1])*(c[0]-a[0])
def facet(P,n,d):
 out=[F(0)]*14
 for i,a in enumerate(P):
  j=(i+1)%7;b=P[j];ex,ey=b[0]-a[0],b[1]-a[1]
  w=dot(n,a);v=dot(n,(ex,ey));coef=[comb(d,k)*w**(d-k)*v**k for k in range(d+1)]
  w0=sum(F(c,(k+1)*(k+2)) for k,c in enumerate(coef));w1=sum(F(c,k+2) for k,c in enumerate(coef))
  out[2*i]+=ey*w0;out[2*i+1]-=ex*w0
  out[2*j]+=ey*w1;out[2*j+1]-=ex*w1
 return out
def fan(P,n,d):
 z=[dot(n,x) for x in P];out=0
 for i in range(1,6):
  h=sum(z[0]**a*z[i]**b*z[i+1]**(d-a-b) for a in range(d+1) for b in range(d-a+1))
  out+=F(orient(P[0],P[i],P[i+1])*h,(d+1)*(d+2))
 return out
def change(P,i,t):
 Q=[list(p) for p in P];Q[i//2][i%2]+=t;return Q
def lag_weights():
 # For any polynomial of degree at most 6, obtain its linear coefficient.
 X=list(range(-3,4));out=[]
 for x in X:
  p=[F(1)]
  for y in X:
   if y==x:continue
   q=[F(0)]*(len(p)+1)
   for j,c in enumerate(p):q[j]-=y*c/F(x-y);q[j+1]+=c/F(x-y)
   p=q
  out.append(p[1])
 return list(zip(X,out))
def bareiss(B):
 A=[r[:] for r in B];prev=1;sgn=1
 for k in range(len(A)-1):
  i=next(i for i in range(k,len(A)) if A[i][k])
  if i!=k:A[i],A[k]=A[k],A[i];sgn=-sgn
  for i in range(k+1,len(A)):
   for j in range(k+1,len(A)):
    y=A[i][j]*A[k][k]-A[i][k]*A[k][j]
    assert y%prev==0
    A[i][j]=y//prev
  for i in range(k+1,len(A)):A[i][k]=0
  prev=A[k][k]
 return sgn*A[-1][-1]
def main():
 primary=[(i,i**3+i*i) for i in range(7)]
 tied=[(0,0),(2,0),(4,1),(5,3),(4,6),(2,7),(0,4)]
 assert sum(dot(N[0],q)==0 for q in tied)==2
 assert sum(dot(N[1],q)==0 for q in tied)==2
 matches=0
 for P,res in [(primary,713004),(tied,710586)]:
  assert all(orient(*t)>0 for t in combinations(P,3))
  J=[]
  for d in range(5):
   for n in N[:d+1]:
    A=facet(P,n,d)
    assert A==[sum(w*fan(change(P,k,t),n,d) for t,w in lag_weights()) for k in range(14)]
    matches+=14
    assert all((60*v).denominator==1 for v in A)
    J.append([int(60*v) for v in A])
  D=bareiss(J)
  assert D%PRIME==res*pow(60,14,PRIME)%PRIME
  print('fixture',P,'exact determinant of 60J =',D,'det J mod prime =',res)
 print(f'{matches} independent fan-vs-facet matrix entries; tied fixture has two measured support-direction ties')
if __name__=='__main__':main()
