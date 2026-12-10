#!/usr/bin/env python3
import sympy as s
from math import factorial
u,v,w,a,b,k,l,m,S0=s.symbols("u v w a b k l m S0")
U=(u,v,w)
a0=(a,b,-a-b)
x=sum(ai*ui for ai,ui in zip(a0,U))
sumsq=sum(ai**2 for ai in a0)
prod=s.prod(a0)
def E(p):
    return s.expand(sum(coef*s.Rational(2*factorial(i)*factorial(j)*factorial(q),factorial(i+j+q+2))
                        for (i,j,q),coef in s.Poly(p,*U).terms()))
assert E(x)==0
assert s.expand(E(x*x)-sumsq/12)==0
assert s.expand(E(x**4)-sumsq**2/60)==0
assert s.expand(E(x**6)-(sumsq**3/8+prod**2)/28)==0
W=s.Matrix([[E(i*j) for j in U] for i in U])
assert W==(s.eye(3)+s.ones(3))/12
g=[s.Rational(2,5)*ai**2-sumsq/20 for ai in a0]
f=k*x*x+l*x+m
b0=s.Matrix([k*gi+l*ai+m for gi,ai in zip(g,a0)])
assert all(s.expand(z)==0 for z in W*b0-s.Matrix([E(ui*f) for ui in U]))
assert s.expand(E((f-sum(bi*ui for bi,ui in zip(b0,U)))**2)-s.Rational(3,400)*k*k*sumsq*sumsq)==0
Ylevel=s.Matrix(s.symbols("y0:3"))
Y=sum(yi*ui for yi,ui in zip(Ylevel,U))
H=(Y-f)**2-s.Rational(9,20)*k*k*x**4+28*x**6-s.Rational(9,2)*S0*S0*x*x+S0**3/4
error=Ylevel-b0
answer=(error.T*W*error)[0]+prod**2+(sumsq-S0)**2*(sumsq+2*S0)/8
assert s.expand(E(H)-answer)==0
print("PASS exact two-summary triangle regression and nonnegative decomposition")
