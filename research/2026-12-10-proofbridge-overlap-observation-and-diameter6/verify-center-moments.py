"""Rational replay; no external packages."""
from fractions import Fraction as F
from itertools import product
from math import comb, factorial

def add(a,b):
    return [(a[i] if i<len(a) else 0)+(b[i] if i<len(b) else 0)
            for i in range(max(len(a),len(b)))]

def scalar(k,a):
    return [k*x for x in a]

def mul(a,b):
    c=[F(0)]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            c[i+j]+=x*y
    return c

def monomial(j):
    return [F(0)]*j+[F(1)]

def val(poly,x):
    out=F(0)
    for a in reversed(poly):
        out=out*x+a
    return out

def kernel(j,r):
    if j%2:
        return F(0)
    h=j//2
    return F(comb(2*h,h),h+1)*r**(2*h)/4**h

def blur(a,r):
    return [sum((a[j]*comb(j,k)*kernel(j-k,r) for j in range(k,len(a))),F(0))
            for k in range(len(a))]

def inverses(r,n):
    T=[]
    for j in range(n+1):
        a=monomial(j)
        for h in range(1,j+1):
            a=add(a,scalar(-comb(j,h)*kernel(h,r),T[j-h]))
        assert blur(a,r)==monomial(j)
        T.append(a)
    return T

radii=[F(1,3),F(3,4),F(2)]
for r in radii:
    inverses(r,15)
r=F(3,4)
T=inverses(r,15)
C=max(sum(abs(x) for x in t) for t in T)
X=range(-3,4)
cases=checks=0
for signs in product((-1,0,1),repeat=7):
    if 1 not in signs or -1 not in signs:
        continue
    sites=[(x,s) for x,s in zip(X,signs) if s]
    roots=[F(a+b,2) for (a,i),(b,j) in zip(sites,sites[1:]) if i!=j]
    Q=[F(1)]
    for s in roots:
        Q=mul(Q,[-s/6,F(1,6)])
    if val(Q,sites[0][0])*sites[0][1]<0:
        Q=scalar(-1,Q)
    assert sum(abs(a) for a in Q)<=1
    R=[F(0)]
    for j,a in enumerate(Q):
        R=add(R,scalar(a,T[j]))
    assert sum(abs(a) for a in R)<=C
    assert blur(R,r)==Q
    assert all(val(Q,b)*s>0 for b,s in sites)
    for b,s in sites:
        if s<0:
            continue
        delta=min(abs(b-a) for a,t in sites if t<0)
        assert all(abs(b-a)>=F(delta,2) for a in roots)
        m=max(signs.count(1),signs.count(-1))
        assert abs(val(Q,b))>=F(delta,12)**(2*m-1)
        checks+=1
    cases+=1

views=[F(0),F(1),F(-3,5),F(4,5),F(5,13),F(12,13)]
h=F(1,11)
lower=0
for m in range(1,9):
    k=2*m-1
    for direction in views:
        for j in range(k+1):
            observed=blur(monomial(j),r)
            moment=sum(((-1)**i*comb(k,i)*val(observed,i*direction*h)
                        for i in range(k+1)), F(0))
            expected=F(0) if j<k else (-1)**k*factorial(k)*(direction*h)**k
            assert moment==expected
            lower+=1
print({"triangular_monomials":len(radii)*16,"sign_clouds":cases,
       "positive_site_bounds":checks,"lower_moment_equalities":lower})
