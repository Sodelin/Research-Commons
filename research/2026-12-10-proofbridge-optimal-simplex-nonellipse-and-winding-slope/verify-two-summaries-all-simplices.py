#!/usr/bin/env python3
"""Exact finite replay of the general diagonal regression identities.
The universal identities and global localization are proved in the companion note.
"""
from fractions import Fraction as F
from math import factorial, prod
import random

def hom(a,K):
    h=[F(1)]+[F(0)]*K
    for x in a:
        for k in range(1,K+1):
            h[k]+=x*h[k-1]
    return h

def reciprocal_from_first(h,K):
    n=len(h)-1
    c=[F(1)]+[F(0)]*n
    for j in range(1,n+1):
        c[j]=-sum(h[j-i]*c[i] for i in range(j))
    H=[F(1)]+[F(0)]*K
    for j in range(1,K+1):
        H[j]=-sum(c[i]*H[j-i] for i in range(1,min(n,j)+1))
    assert H[:n+1]==h
    return H

def rising(n,K):return prod(n+i for i in range(K))

rng=random.Random(1201900)
for n in range(3,11):
    for _ in range(12):
        raw=[F(rng.randint(-9,9),rng.randint(1,5)) for _ in range(n)]
        a=[x-sum(raw)/n for x in raw]
        h=hom(a,2*n)
        assert h[1]==0
        for k in range(2,n):
            q=[sum(x**j*h[k-j] for j in range(k+1)) for x in a]
            assert sum(q)==(n+k)*h[k]
            assert sum(x*x for x in q)==(n+k)*h[k]**2+2*sum((k-j)*h[2*k-j]*h[j] for j in range(k))
            C=F(n*(n+1)*factorial(k)**2,rising(n,k+1)**2)
            residual=F(factorial(2*k),rising(n,2*k))*h[2*k]-C*(sum(x*x for x in q)-sum(q)**2/(n+1))
            Ak=F((k-1)*(n+k),n+1)
            expected=(F(factorial(2*k),rising(n,2*k))-2*k*C)*h[2*k]+C*Ak*h[k]**2-2*C*sum((k-j)*h[j]*h[2*k-j] for j in range(2,k))
            assert residual==expected and residual>=0
        vals=[]
        for step in (-1,0,1,2):
            first=h[:n]+[h[n]+step]
            vals.append(reciprocal_from_first(first,2*n)[2*n])
        assert vals[0]-2*vals[1]+vals[2]==2
        assert vals[1]-2*vals[2]+vals[3]==2
print("PASS exact diagonal regression identities and final coefficient quadratic for n=3,…,10")
