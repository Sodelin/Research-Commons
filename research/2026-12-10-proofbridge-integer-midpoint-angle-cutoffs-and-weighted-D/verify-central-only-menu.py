#!/usr/bin/env python3
"""Exact regular-affine even moment divisibility calculation."""
from itertools import combinations
from sympy import Matrix, Poly, QQ, Rational as Q, cancel, expand, symbols

U,V,t,z,x,y=symbols("U V t z x y")
P=((1,0),(0,1),(-1,1),(-1,0),(0,-1),(1,-1))
def row(d):
    g=[0]*6
    for i,p in enumerate(P):
        j=(i+1)%6
        q=P[j]
        dx,dy=q[0]-p[0],q[1]-p[1]
        A,B=U*p[0]+V*p[1],U*q[0]+V*q[1]
        den=(d+1)*(d+2)
        m0=sum(Q(d-k+1,den)*A**(d-k)*B**k for k in range(d+1))
        m1=sum(Q(k+1,den)*A**(d-k)*B**k for k in range(d+1))
        for k,v in ((i,m0),(j,m1)):
            if k>=3:v=-v
            g[2*(k%3)]+=dy*v
            g[2*(k%3)+1]-=dx*v
    return Matrix([[expand(q) for q in g]])
def coeff(f,d):
    return Matrix([[Poly(x,U,V).coeff_monomial(U**(d-i)*V**i) for x in f]
                   for i in range(d+1)])
E=coeff(row(0),0).col_join(coeff(row(2),2))
Hp=Q(45,2)*Matrix([Q(5,3),Q(-7,3),Q(-7,3),Q(5,3),1,-1])
Hm=Q(105,2)*Matrix([Q(-2,7),1,-1,Q(2,7),0,0])
Hr=Q(14,3)*Matrix([1,-2,2,-1,1,1])
Hbasis=Matrix.hstack(Hp,Hm,Hr)
assert E.rank()==3 and Hbasis.rank()==3 and E*Hbasis==Matrix.zeros(4,3)
Fp=4*U**4+25*U**3*V-66*U**2*V**2+25*U*V**3+4*V**4
Fm=-(U**2-V**2)*(4*U**2-19*U*V+4*V**2)
Gp=Q(45,7)*(U**2-U*V+V**2)*(U**4+7*U**3*V-18*U**2*V**2+7*U*V**3+V**4)
Gm=-Q(15,28)*(U**2-V**2)*(12*U**4-58*U**3*V+49*U**2*V**2-58*U*V**3+12*V**4)
H=U*V*(U-2*V)*(U-V)*(U+V)*(2*U-V)
assert list(map(expand,row(4)*Hbasis-Matrix([[Fp,Fm,0]])))==[0,0,0]
assert list(map(expand,row(6)*Hbasis-Matrix([[Gp,Gm,H]])))==[0,0,0]
F=Poly(x*Fp+y*Fm,U,V)
A,B,C,D,E=[F.coeff_monomial(U**(4-j)*V**j) for j in range(5)]
assert expand(12*A*E-3*B*D+C*C-891*(3*x*x+y*y))==0
assert expand(72*A*C*E+9*B*C*D-27*A*D*D-27*B*B*E-2*C*C*C+
              7290*x*(x-y)*(x+y))==0
def dh(P):
    return Poly(P.subs({U:1,V:z}),z,domain=QQ.frac_field(t))
F=dh(Fp+t*Fm)
assert expand(F.LC()-4*(t+1))==0
G,R=dh(Gp+t*Gm).rem(F),dh(H).rem(F)
assert cancel(G.nth(2)*R.nth(3)-G.nth(3)*R.nth(2)-23625*(t-1)/(32*(t+1)))==0
def det(p,q): return p[0]*q[1]-p[1]*q[0]
S=((1,-1),(1,0),(2,1),(1,1),(1,2),(0,1))
ratios=set()
for a,b,c,d in combinations(S,4):
    r=Q(det(a,c)*det(b,d),det(a,d)*det(b,c))
    ratios.add(max(r,r/(r-1)))
assert ratios=={2,3,4}
print("PASS actual even moment pencil, divisibility minor, and regular axis ratios")
