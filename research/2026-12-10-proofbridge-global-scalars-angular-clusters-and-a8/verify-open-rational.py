#!/usr/bin/env python3
"""Exact signed-fan rational verification of the two local rank fixtures."""
from fractions import Fraction as F
from itertools import combinations
u,t=F(2,5),F(1,100)
P=[(u+t,0),(1+t,0),(1,u+t),(u,1+t),(0,1),(0,u)]
Q=[(y,x) for x,y in reversed(P)]
assert set(P)!=set(Q)
assert len({tuple(P[j][k]+P[j+3][k] for k in (0,1)) for j in range(3)})>1
L=sum(P[j][0] for j in (0,2,4))
assert L==sum(P[j][0] for j in (1,3,5))
assert all((L-x-y,x)==P[(i+2)%6] for i,(x,y) in enumerate(P))
def det(a,b):return a[0]*b[1]-a[1]*b[0]
def sub(a,b):return [a[i]-b[i] for i in range(2)]
for V in (P,Q):
    assert all(det(sub(b,a),sub(c,a))>0 for a,b,c in combinations(V,3))
def J(V,U,W,k):
    row=[0]*12; value=0; C=(k+1)*(k+2)
    for i,p in enumerate(V):
        j=(i+1)%6;q=V[j]
        a,b=U*p[0]+W*p[1],U*q[0]+W*q[1]
        E=det(p,q)
        T=sum(a**r*b**(k-r) for r in range(k+1))
        A=sum(r*a**(r-1)*b**(k-r) for r in range(1,k+1))
        B=sum((k-r)*a**r*b**(k-r-1) for r in range(k))
        value+=E*T
        for l,e,n in ((0,(1,0),U),(1,(0,1),W)):
            row[2*i+l]+=det(e,q)*T+E*n*A
            row[2*j+l]+=det(p,e)*T+E*n*B
    return [F(x,C) for x in row],F(value,C)
def determinant(A):
    A=[x.copy() for x in A];D=F(1)
    for j in range(len(A)):
        z=next((i for i in range(j,len(A)) if A[i][j]),None)
        if z is None:return F(0)
        if z!=j:A[j],A[z]=A[z],A[j];D=-D
        a=A[j][j];D*=a
        for i in range(j+1,len(A)):
            if A[i][j]:
                f=A[i][j]/a;A[i]=[v-f*w for v,w in zip(A[i],A[j])]
    return D
ns=[(1,0),(0,1),(1,1)]
for d,count,augment in ((4,3,False),(6,2,True)):
    tests=[(U,W,k) for k in range(d+1) for U,W in ns[:min(k+1,count)]]
    A=[]
    for V in (P,Q):
        rows=[J(V,*a) for a in tests]
        D=determinant([j+[m] if augment else j for j,m in rows])
        assert D
        A.append((rows,D))
    assert [v for _,v in A[0][0]]==[v for _,v in A[1][0]]
    print("PASS rational equality and full determinants","normalized" if augment else "raw",d,A[0][1],A[1][1])
