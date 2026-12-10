#!/usr/bin/env python3
"""Exact modular checks for both odd polygon shape-tilt witness parities."""
from math import comb,isqrt
from fractions import Fraction as F
from itertools import combinations
p=1000003
assert all(p%d for d in range(2,isqrt(p)+1))
def mod(x):
    x=F(x);return x.numerator*pow(x.denominator,-1,p)%p
def polygon(q,eta):
    s=q if q%2 else q+1;l=(s-1)//2;r=(2*q+1-s)//2
    de,c,t=F(1,10),F(1,50),F(1,100)
    knots=[]
    for i in range(l+1):
        z=F(i,l);x=de*z
        knots.append((x,c+(1-c)*z+t*x*(1-x),eta*(1-z)))
    for i in range(1,r+1):
        z=F(i,r);x=de+(1-de)*z
        knots.append((x,1-z+t*x*(1-x),0))
    P=[(x,g-f) for x,f,g in knots]+[(x,g+f) for x,f,g in knots[-2::-1]]
    assert len(P)==2*q+1
    assert all((b[0]-a[0])*(c[1]-a[1])-(b[1]-a[1])*(c[0]-a[0])>0
               for a,b,c in combinations(P,3))
    return [(mod(x),mod(y)) for x,y in P]
def row(P,k,l,coeff):
    R=[0]*(2*len(P))
    for i,(x,y) in enumerate(P):
        j=(i+1)%len(P);X,Y=P[j];dx,dy=(X-x)%p,(Y-y)%p
        A=[comb(k,a)*pow(x,k-a,p)*pow(dx,a,p)%p for a in range(k+1)]
        B=[comb(l,b)*pow(y,l-b,p)*pow(dy,b,p)%p for b in range(l+1)]
        L=sum(a*b*coeff[s+t][0] for s,a in enumerate(A) for t,b in enumerate(B))%p
        H=sum(a*b*coeff[s+t][1] for s,a in enumerate(A) for t,b in enumerate(B))%p
        R[2*i]+=dy*L;R[2*i+1]-=dx*L;R[2*j]+=dy*H;R[2*j+1]-=dx*H
    return [i%p for i in R]
def rank(R):
    k=0
    for j in range(len(R[0])):
        i=next((i for i in range(k,len(R)) if R[i][j]),None)
        if i is None:continue
        R[k],R[i]=R[i],R[k]
        I=pow(R[k][j],-1,p)
        for i in range(k+1,len(R)):
            if R[i][j]:
                a=R[i][j]*I%p;R[i]=[(x-a*y)%p for x,y in zip(R[i],R[k])]
        k+=1
    return k
for q in range(2,13):
    N=2*q+1;d=q+1
    coeff=[(pow((k+1)*(k+2),-1,p),pow(k+2,-1,p)) for k in range(d+1)]
    tests=[(k-j,j) for k in range(d+1) for j in range(min(k,3)+1)]
    assert len(tests)==2*N
    for eta,want in ((0,2*N-1),(F(1,10000),2*N)):
        P=polygon(q,eta)
        assert rank([row(P,k,l,coeff) for k,l in tests])==want,(N,eta)
print("PASS exact reflected and tilted mixed ranks for all odd N=5..25")
