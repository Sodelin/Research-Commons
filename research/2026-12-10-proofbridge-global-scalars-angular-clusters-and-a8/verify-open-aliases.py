#!/usr/bin/env python3
"""Regular exact hexagon aliases at the normalized two-ray local threshold."""
from fractions import Fraction as F
from itertools import combinations
from math import isqrt
P=1000003
assert all(P%d for d in range(2,isqrt(P)+1))
u,t=F(2,5),F(1,100)
v=[(u+t,0),(1+t,0),(1,u+t),(u,1+t),(0,1),(0,u)]
w=[(y,x) for x,y in reversed(v)]

def cross(a,b,c):
    return (b[0]-a[0])*(c[1]-a[1])-(b[1]-a[1])*(c[0]-a[0])

assert all(cross(a,b,c)>0 for V in (v,w) for a,b,c in combinations(V,3))
assert set(v)!=set(w)
assert len({tuple(v[j][k]+v[j+3][k] for k in (0,1)) for j in range(3)})>1
x=[p[0] for p in v]
assert [p[1] for p in v]==[x[(i-2)%6] for i in range(6)]
L=sum(x[::2]); assert L==sum(x[1::2])
C=[v[i][0]*v[(i+1)%6][1]-v[i][1]*v[(i+1)%6][0] for i in range(6)]
assert all(C[i]-C[(i+2)%6]==L*(x[i]-x[(i+1)%6]) for i in range(6))

def mod(x):
    x=F(x)
    return x.numerator*pow(x.denominator,-1,P)%P

def row(V,U,W,k):
    n=len(V)
    z=[(U*x+W*y)%P for x,y in V]
    J=[0]*(2*n)
    mass=0
    for i,(x,y) in enumerate(V):
        j=(i+1)%n
        X,Y=V[j]
        dx,dy=X-x,Y-y
        h=[pow(z[i],k-r,P)*pow(z[j],r,P) for r in range(k+1)]
        a=sum((k+1-r)*s for r,s in enumerate(h))
        b=sum((r+1)*s for r,s in enumerate(h))
        J[2*i]+=a*dy
        J[2*i+1]-=a*dx
        J[2*j]+=b*dy
        J[2*j+1]-=b*dx
        mass+=(x*Y-y*X)*sum(h)
    return [j%P for j in J],mass%P

def pivots(A):
    A=[r[:] for r in A]; out=[]
    for j in range(len(A[0])):
        k=len(out)
        i=next((i for i in range(k,len(A)) if A[i][j]),None)
        if i is None:
            continue
        A[i],A[k]=A[k],A[i]
        out.append(A[k][j])
        inv=pow(out[-1],-1,P)
        for i in range(k+1,len(A)):
            f=A[i][j]*inv%P
            if f:
                A[i][j:]=[(a-f*b)%P for a,b in zip(A[i][j:],A[k][j:])]
    return out

menu=((1,0),(0,1))
for name,V in (("P",v),("Q",w)):
    V=[(mod(x),mod(y)) for x,y in V]
    norm=[j+[a] for k in range(7) for n in menu[:min(k+1,2)]
          for j,a in [row(V,*n,k)]]
    assert len(norm)==len(norm[0])==len(pivots(norm))==13
    print("PASS",name,"normalized pair d6 augmented",pivots(norm))
