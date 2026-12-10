#!/usr/bin/env python3
"""Independent exact generic and antidiagonal degree-four strict hexagon replay."""
import sympy as s
from sympy.polys.matrices import DomainMatrix
u,v,U,V=s.symbols("u v U V")
P=[(u,0),(1,0),(1,v),(u,1),(0,1),(0,v)]
def det2(p,q):return p[0]*q[1]-p[1]*q[0]
def row(d):
    w=[U*p[0]+V*p[1] for p in P]
    R=[0]*12
    for i,p in enumerate(P):
        j=(i+1)%6;q=P[j];a,b=w[i],w[j]
        T=sum(a**k*b**(d-k) for k in range(d+1))
        Ta=sum(k*a**(k-1)*b**(d-k) for k in range(1,d+1))
        Tb=sum((d-k)*a**k*b**(d-k-1) for k in range(d))
        for l,e in enumerate(((1,0),(0,1))):
            m=(U,V)[l]
            R[2*i+l]+=det2(e,q)*T+det2(p,q)*m*Ta
            R[2*j+l]+=det2(p,e)*T+det2(p,q)*m*Tb
    return [s.Poly(x/s.Integer((d+1)*(d+2)),U,V) for x in R]
rows=[row(d) for d in range(5)]
def mixed(d,i):
    return [p.coeff_monomial(U**(d-i)*V**i) for p in rows[d]]
T=[mixed(d,i) for d in range(4) for i in range(d+1)]+[mixed(4,0)]
def determinant(R):
    M=DomainMatrix.from_Matrix(R)
    return s.factor(M.domain.to_sympy(M.det()))
d=determinant(s.Matrix(T+[mixed(4,4)]).subs({u:s.Rational(1,3),v:s.Rational(1,4)}))
assert d==-s.Rational(73,197209876154705510400000)
print("PASS generic nonzero minor",d,flush=True)
x=u*(1-u)
c=u**10*(u-1)**10*(2*u-1)**4*(3*x*x+5*x-5)*(3*x*x-8*x-10)/4478976000000
for i,expected in enumerate((c,0,-c,0),1):
    d=determinant(s.Matrix(T+[mixed(4,i)]).subs(v,1-u).applyfunc(s.expand))
    assert s.expand(d-expected)==0
print("PASS antidiagonal determinant equals c(u) U V (U^2-V^2)")
