#!/usr/bin/env python3
"""Independent exact replay via signed triangle moments, not edge shape derivatives."""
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



from sympy import cancel, fraction
T=Rational
p={a:1,b:1}
def R(d):return rows(d,-1).subs(p)
basis=Matrix.hstack(T(45,2)*Matrix([T(5,3),T(-7,3),T(-7,3),T(5,3),1,-1]),
                    T(105,2)*Matrix([T(-2,7),1,-1,T(2,7),0,0]),
                    T(14,3)*Matrix([1,-2,2,-1,1,1]))
E=R(0).col_join(R(2))
assert E.rank()==3 and E*basis==Matrix.zeros(4,3)
P4=R(4)*basis; P6=R(6)*basis
F0,F1,Z=(form(P4[:,i],4) for i in range(3))
G0,G1,H=(form(P6[:,i],6) for i in range(3))
assert Z==0 and F0==4*U**4+25*U**3*V-66*U**2*V**2+25*U*V**3+4*V**4
assert expand(F1+(U**2-V**2)*(4*U**2-19*U*V+4*V**2))==0
assert expand(G0-T(45,7)*(U**2-U*V+V**2)*(U**4+7*U**3*V-18*U**2*V**2+7*U*V**3+V**4))==0
assert expand(G1+T(15,28)*(U**2-V**2)*(12*U**4-58*U**3*V+49*U**2*V**2-58*U*V**3+12*V**4))==0
assert expand(H-U*V*(U-2*V)*(U-V)*(U+V)*(2*U-V))==0
t=symbols('t'); field=QQ.frac_field(t)
def rem(f):
 return Poly(f.subs(U,1),V,domain=field).rem(Poly((F0+t*F1).subs(U,1),V,domain=field))
R0,R1=rem(G0+t*G1),rem(H)
minor=cancel(R0.nth(2)*R1.nth(3)-R0.nth(3)*R1.nth(2))
assert cancel(minor-23625*(t-1)/(32*(t+1)))==0
print('PASS independent signed-triangle central-only regular divisibility minor:',factor(minor))
