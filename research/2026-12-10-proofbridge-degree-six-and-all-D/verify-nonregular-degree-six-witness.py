#!/usr/bin/env python3
"""Exact construction of a nonregular central hexagon requiring degree six with four rays."""
from itertools import combinations
from sympy import Matrix, Poly, QQ, Rational, expand, factor, symbols

a,b,U,V,u,v,w,x,y=symbols("a b U V u v w x y")
points=((1,0),(0,1),(-a,b),(-1,0),(0,-1),(a,-b))

def tri(d):
    out=[0]*12
    for i in range(6):
        j=(i+1)%6
        x,y=points[i]; z,w=points[j]
        L=U*x+V*y; R=U*z+V*w
        # Signed integral over triangle [0, p_i, p_j] is det * raw / ((d+1)(d+2)).
        raw=sum(L**(d-k)*R**k for k in range(d+1))
        fx=sum((d-k)*L**(d-k-1)*R**k for k in range(d))
        fy=sum(k*L**(d-k)*R**(k-1) for k in range(1,d+1))
        de=x*w-y*z
        for at,val in ((2*i,w*raw+de*fx*U),(2*i+1,-z*raw+de*fx*V),
                       (2*j,-y*raw+de*fy*U),(2*j+1,x*raw+de*fy*V)):
            out[at]+=val
    return [expand(m*Rational(1,(d+1)*(d+2))) for m in out]

def rows(d,sign):
    t=tri(d)
    ps=[Poly(t[i]+sign*t[i+6],U,V) for i in range(6)]
    return Matrix([[p.coeff_monomial(U**(d-j)*V**j) for p in ps] for j in range(d+1)])

def form(v,d):
    return expand(sum(z*U**(d-j)*V**j for j,z in enumerate(v)))



point={a:2,b:Rational(3,2)}
E=rows(0,-1).col_join(rows(2,-1)).subs(point)
M4=rows(4,-1).subs(point); M6=rows(6,-1).subs(point)
h=Matrix([4800,-6180,1480,-500,360,0])
k=Matrix([-1200,1680,320,-400,0,360])
assert E.rank()==4 and E*h==E*k==Matrix.zeros(4,1)
A,B=M4*h,M4*k
assert list(A)==[-480,2252,-3540,1983,-250]
assert list(B)==[-240,-1352,4080,-2838,475]
assert Matrix.hstack(A,B).rank()==2
F,G=[form(z,4).subs(U,1) for z in (A,B)]
K,L=[form(M6*z,6).subs(U,1) for z in (h,k)]
tau0,tau1=Rational(-55,1000),Rational(-54,1000)
endpoints=(tau0,tau1)
intervals=[(Rational(x,100),Rational(y,100)) for x,y in
           ((43,45),(59,61),(114,116),(555,557))]
for index,(l,r) in enumerate(intervals):
    for t in endpoints:
        P=F+t*G
        assert (P.subs(V,l)<0)==(index%2==0)
        assert (P.subs(V,r)>0)==(index%2==0)
        assert P.subs(V,l)*P.subs(V,r)<0
def invariant(f):
    A,B,C,D,E=list(f)
    return 12*A*E-3*B*D+C*C,72*A*C*E+9*B*C*D-27*A*D*D-27*B*B*E-2*C*C*C
def threshold(t):
    i,j=invariant(A+t*B)
    return 21**3*j*j-162**2*i**3
assert threshold(tau0)<0<threshold(tau1)
# Exact positive sextic on the whole second root interval.
z=symbols("z")
lower=[]
for t in endpoints:
    Q=Poly((K+t*L).subs(V,Rational(3,5)+z),z)
    floor=Q.nth(0)-sum(abs(Q.nth(i))*Rational(1,100)**i for i in range(1,7))
    assert floor>0
    lower.append(int(floor))
# Strict and nonexceptional: tangent degree-1/3 determinant nonzero.
pq=(Rational(5,2),Rational(3,2),Rational(1,2))
assert all(r>0 for r in pq) and max(pq)*2>sum(pq)
O=rows(1,1).col_join(rows(3,1)).subs(point)
assert O.det()!=0
print("PASS basis, four common rational root brackets, Gardner invariant crossing, positive sextic at root 2; integer lower bounds",lower)
