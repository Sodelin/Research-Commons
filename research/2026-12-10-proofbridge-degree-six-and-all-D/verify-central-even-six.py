#!/usr/bin/env python3
"""Exact algebra for the universal even degree-six strict central hexagon proof."""
from itertools import combinations
from sympy import Matrix, Poly, Rational as Q, expand, symbols

a,b,U,V,m,n=symbols("a b U V m n")
p,q,r,S=a+b-1,a-b+1,1-a+b,a+b+1
L=m+n
P=((1,0),(0,1),(-a,b),(-1,0),(0,-1),(a,-b))

def row(d):
    out=[0]*6
    for i,pt in enumerate(P):
        j=(i+1)%6
        qt=P[j]
        dx,dy=qt[0]-pt[0],qt[1]-pt[1]
        A,B=U*pt[0]+V*pt[1],U*qt[0]+V*qt[1]
        den=(d+1)*(d+2)
        left=sum(Q(d-k+1,den)*A**(d-k)*B**k for k in range(d+1))
        right=sum(Q(k+1,den)*A**(d-k)*B**k for k in range(d+1))
        for k,w in ((i,left),(j,right)):
            w=w if k<3 else -w
            out[2*(k%3)]+=dy*w
            out[2*(k%3)+1]-=dx*w
    return Matrix([[expand(z) for z in out]])

def coeff(f,d,u,v):
    return Matrix([[Poly(x,u,v).coeff_monomial(u**(d-i)*v**i) for x in f]
                   for i in range(d+1)])
def zero(x):
    return all(expand(y)==0 for y in x)
def determinant(M,expected):
    assert expand(M.det(method="domain-ge")-expected)==0

E=coeff(row(0),0,U,V).col_join(coeff(row(2),2,U,V))
determinant(E[:,:4],-(a-b)*r*q*S**2/54)
X=(b+1)*m+b*n
Y=a*m+(a+1)*n
Z=-a*m+b*n
assert expand(Z+a*X-b*Y)==0
assert expand(X+Y-S*L)==expand(X-Z-S*m)==expand(Y+Z-S*n)==0
A=Matrix([[r*X*X,r*X*Y,0,0,0,0]])
B=Matrix([[0,0,q*Y*X,q*Y*Y,0,0]])
C=Matrix([[0,0,0,0,-p*Z*X,-p*Z*Y]])
F=L*m*A+L*n*B+m*n*C
G=X**2*L*m*A+Y**2*L*n*B+Z**2*m*n*C
D=(2*(b-1)*m-q*n)*A+(-r*m+2*(a-1)*n)*B+(-r*m-q*n)*C
Q0=(b+1)**2*m**2+2*(S-a*b)*m*n+(a+1)**2*n**2
assert zero(G-Q0*F-S*L*m*n*D)

# Direct verification that these simplify the actual directional moment rows
# once the area and complete quadratic moment derivatives vanish.
u,v,w=X**2,Y**2,Z**2
e1=u+v+w
e2=u*v+u*w+v*w
e3=u*v*w
J=[row(d).subs({U:X,V:Y},simultaneous=True) for d in (0,2,4,6)]
assert zero(15*J[2]-6*e1*J[1]+e2*J[0]-2*S**2*F)
assert zero(28*J[3]-15*e1*J[2]+6*e2*J[1]-e3*J[0]-2*S**2*G)
print("PASS actual boundary moment identities and sextic reduction")

tests=[
 ((0,1),-(a-1)*(a+1)*r*q**2*S**2/54),
 ((1,0),(b-1)*(b+1)*r**2*q*S**2/54),
 ((1,-1),(a-b)*(a+b)*r*q*p*S**2/54),
]
for (m0,n0),expected in tests:
    determinant(E.col_join(F.subs({m:m0,n:n0}))[:,:5],expected)
determinant(E.col_join(coeff(D,3,m,n)[:2,:]),(b-1)*r**4*q**2*p**2*S**3/27)
h=Matrix([a*q*p,-(b+1)*q*p,(a+1)*r*p,-b*r*p,r*q,r*q])
assert zero(E*h)
W=(2*a-b-1)*m+(a-2*b+1)*n
assert zero(F*h-Matrix([p*q*r*S*L*m*n*W]))
special=(D*h)[0].subs({m:a-2*b+1,n:-(2*a-b-1)},simultaneous=True)
assert expand(special+3*(a-1)*(a-b)*(b-1)*p*q*r*S**3)==0
print("PASS rank, common special line, and fourth-root nondivisibility")
