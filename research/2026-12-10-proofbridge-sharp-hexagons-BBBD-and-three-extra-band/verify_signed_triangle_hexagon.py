#!/usr/bin/env python3
"""Independent exact replay via signed triangle moments, not edge shape derivatives."""
from itertools import combinations
from sympy import Matrix, Poly, QQ, Rational, expand, factor, symbols

a,U,V,u,v,w,x,y=symbols("a U V u v w x y")
points=((1,0),(0,1),(-a,a),(-1,0),(0,-1),(a,-a))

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

O=rows(1,1).col_join(rows(3,1))
q=2*a*a-a-2; r=20*a**3-11*a-2
assert factor(O.det(method="domain-ge")-(2*a-1)*(2*a+1)*q*r/18000)==0
witness=((q,(Rational(1,8)-5*a/4,7*a/4-Rational(3,8),
             7*a/4-Rational(3,8),Rational(1,8)-5*a/4,1,1),-1),
         (r,(-11*a*a+8*a+Rational(9,4),-19*a*a+8*a+Rational(9,4),
             19*a*a-8*a-Rational(9,4),11*a*a-8*a-Rational(9,4),-1,1),1))
for f,h,sl in witness:
    mod=Poly(f,a,domain=QQ)
    rem=lambda f: Poly(f,a,domain=QQ).rem(mod).as_expr()
    assert all(rem(g)==0 for g in O*Matrix(h))
    F=form(rows(5,1)*Matrix(h),5)
    assert rem(F.subs({U:1,V:sl}))==0 and rem(F.subs({U:0,V:1}))!=0

A=Matrix([u,v,v,u,w,-w]).jacobian((u,v,w))
B=Matrix([u,v,-v,-u,w,w]).jacobian((u,v,w))
E=rows(0,-1).col_join(rows(2,-1))
assert factor((E*A)[:3,:].det()-4*(a-1)*(2*a+1)/9)==0
K=Matrix.hstack(*(E*B).nullspace())
D=2*a*a+3*a+2
assert factor((rows(4,-1)*B*K)[:2,:].det()-4*(a-1)*(a+1)*(2*a-1)*(2*a+1)**2/(225*D))==0
F4=rows(4,-1).subs(a,1)
Ip=A*Matrix.hstack(*(E*A).subs(a,1).nullspace())
Im=B*Matrix.hstack(*(E*B).subs(a,1).nullspace())
assert Ip.cols==1 and Im.cols==2
Fplus=4*U**4+25*U**3*V-66*U**2*V**2+25*U*V**3+4*V**4
Fminus=-(U**2-V**2)*(4*U**2-19*U*V+4*V**2)
assert form(F4*Ip[:,0],4)==expand(2*Fplus/45)
assert form(F4*Im[:,0],4)==expand(2*Fminus/105)
assert form(F4*Im[:,1],4)==expand(4*Fminus/105)
def invariant(f):
    A,B,C,D,E=[Poly(f,U,V).coeff_monomial(U**(4-j)*V**j) for j in range(5)]
    return tuple(map(factor,(12*A*E-3*B*D+C*C,
                            72*A*C*E+9*B*C*D-27*A*D*D-27*B*B*E-2*C*C*C)))
assert all(expand(p-q)==0 for p,q in zip(invariant(x*Fplus+y*Fminus),
                                         (891*(3*x*x+y*y),-7290*x*(x-y)*(x+y))))
assert invariant(U*V*(U-2*V)*(2*U+V))==(21,162)
h=Matrix((1,-2,2,-1,1,1))
assert all(rows(d,-1).subs(a,1)*h==Matrix.zeros(d+1,1) for d in (0,2,4))
assert expand(form(rows(6,-1).subs(a,1)*h,6)-3*U*V*(U-2*V)*(U-V)*(U+V)*(2*U-V)/14)==0
print("PASS independent signed-triangle odd determinant, null witnesses, even minors, regular quartic and sextic")
