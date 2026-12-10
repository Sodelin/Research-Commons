#!/usr/bin/env python3
"""Exact tilt derivative examples for even/odd multiples of three."""
from fractions import Fraction as F
from itertools import combinations
from math import isqrt

p=1000003
assert all(p%j for j in range(2,isqrt(p)+1))

def mod(x):
    x=F(x)
    return x.numerator*pow(x.denominator,-1,p)%p

def polygon(n):
    q=n//3
    l=q//2
    delta,rho,c,t=F(1,100),F(1,100),F(1,100),F(1,1000)
    left=[rho*F(i,l-1) for i in range(l)]+[F(1)]
    right=[delta+(1-delta)*F(i,q) for i in range(1,q+1)]
    nodes=[(delta*r, r if n%2==0 else c+(1-c)*r) for r in left]
    nodes += [(x,(1-x)/(1-delta)) for x in right]
    nodes=[(x,y+t*x*(1-x)) for x,y in nodes]
    vs=[(x,-y) for x,y in nodes]+[(x,y) for x,y in nodes[-2::-1] if y]
    assert len(vs)==n
    assert all((b[0]-a[0])*(c[1]-a[1])-(b[1]-a[1])*(c[0]-a[0])>0
               for a,b,c in combinations(vs,3))
    return [(mod(x),mod(y)) for x,y in vs]

def derivative_rows(V,normal,turn,k):
    n=len(V)
    z=[(normal[0]*x+normal[1]*y)%p for x,y in V]
    w=[(turn[0]*x+turn[1]*y)%p for x,y in V]
    value=[0]*(2*n)
    deriv=[0]*(2*n)
    for i in range(n):
        j=(i+1)%n
        dx,dy=(V[j][a]-V[i][a] for a in (0,1))
        av=bv=ad=bd=0
        for h in range(k+1):
            g=k-h
            base=pow(z[i],g,p)*pow(z[j],h,p)
            dp=(g*w[i]*pow(z[i],g-1,p)*pow(z[j],h,p) if g else 0)
            dp+=(h*w[j]*pow(z[i],g,p)*pow(z[j],h-1,p) if h else 0)
            av+=(g+1)*base; bv+=(h+1)*base
            ad+=(g+1)*dp; bd+=(h+1)*dp
        for out,a,b in ((value,av,bv),(deriv,ad,bd)):
            out[2*i]+=dy*a; out[2*i+1]-=dx*a
            out[2*j]+=dy*b; out[2*j+1]-=dx*b
    return [x%p for x in value],[x%p for x in deriv]

def eliminate(A):
    B=[r[:] for r in A]
    rank=0
    det=1
    for j in range(len(B[0])):
        r=next((i for i in range(rank,len(B)) if B[i][j]),None)
        if r is None:
            continue
        if r!=rank:
            B[r],B[rank]=B[rank],B[r]
            det=-det
        u=B[rank][j]
        det=det*u%p
        inv=pow(u,-1,p)
        for i in range(rank+1,len(B)):
            if B[i][j]:
                c=B[i][j]*inv%p
                B[i][j:]=[(x-c*y)%p for x,y in zip(B[i][j:],B[rank][j:])]
        rank+=1
    return rank,det if rank==len(B)==len(B[0]) else 0

for n in (12,15):
    V=polygon(n)
    d=2*n//3
    X=[derivative_rows(V,(1,0),(0,1),k)[0] for k in range(d+1)]
    M=[derivative_rows(V,(1,0),(0,1),k)[1] for k in range(1,d+1)]
    Y,Yt=zip(*(derivative_rows(V,(0,1),(1,0),k) for k in range(2,d+1)))
    A=X+M+list(Y)
    assert len(A)==2*n and eliminate(A)[0]==2*n-1
    detprime=0
    for i,dy in enumerate(Yt,len(X)+len(M)):
        B=A[:]
        B[i]=dy
        detprime=(detprime+eliminate(B)[1])%p
    assert detprime
    print("PASS",n,"rank",2*n-1,"det derivative",detprime,"mod",p)
