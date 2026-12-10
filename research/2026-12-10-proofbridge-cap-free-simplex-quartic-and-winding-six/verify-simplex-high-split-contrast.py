#!/usr/bin/env python3
"""Exact d-symbolic checks for the simplex high-split contrast."""
import sympy as S
d,x,z,t=S.symbols("d x z t",positive=True)
def smom(k,r):return S.prod(r+i for i in range(k))/S.prod(d+1+i for i in range(k))
a=[smom(k,1) for k in range(4)]
b=[smom(k,2) for k in range(4)]
V0=S.factor(a[2]-a[1]**2)
C0=S.factor(a[3]-3*a[1]*a[2]+2*a[1]**3)
p=S.factor((x-a[1])**3-3*V0*(x-a[1])-3*C0*((x-a[1])**2-V0)/(2*V0)-C0)
p0=x**3-S.Rational(6)/(d+3)*x**2+S.Rational(6)/((d+2)*(d+3))*x
assert S.cancel(p-p0)==0
D3=(d+1)*(d+2)*(d+3)
coeffs=[p0.expand().coeff(x,k) for k in range(4)]
mom=[S.factorial(k)*sum(z**i for i in range(k+1))/S.prod(d+i for i in range(1,k+1)) for k in range(4)]
assert S.cancel(sum(coeffs[k]*mom[k] for k in range(4))-6*z*z*(z-1)/D3)==0
low_derivative=sum(coeffs[k]*S.factorial(k)*(S.binomial(k,1))/S.prod(d+i for i in range(1,k+1)) for k in range(1,4))
assert S.cancel(low_derivative)==0
raw=[(u+t*v)/(1+t) for u,v in zip(a,b)]
V=raw[2]-raw[1]**2
C=raw[3]-3*raw[1]*raw[2]+2*raw[1]**3
D=V**3/V0**3-C**2/C0**2
assert S.cancel(D.subs(t,0))==0
assert S.cancel(S.diff(D,t).subs(t,0))==0
assert S.cancel(S.diff(D,t,2).subs(t,0)/2-6*(d+1)**2/(d*(d-1)))==0
print("PASS exact d-symbolic cone influence, zero low derivative, and high-split second-order contrast")
