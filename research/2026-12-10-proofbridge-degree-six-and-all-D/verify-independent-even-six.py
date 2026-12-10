#!/usr/bin/env python3
"""Exact algebra for the universal even degree-six strict central hexagon proof."""
from itertools import combinations
from sympy import Matrix, Poly, Rational as Q, expand, symbols

a,b,U,V,m,n=symbols("a b U V m n")
p,q,r,S=a+b-1,a-b+1,1-a+b,a+b+1
L=m+n
P=((1,0),(0,1),(-a,b),(-1,0),(0,-1),(a,-b))

def tri(d):
    out=[0]*12
    for i in range(6):
        j=(i+1)%6
        x,y=P[i]; z,w=P[j]
        L=U*x+V*y; R=U*z+V*w
        # Signed integral over triangle [0, p_i, p_j] is det * raw / ((d+1)(d+2)).
        raw=sum(L**(d-k)*R**k for k in range(d+1))
        fx=sum((d-k)*L**(d-k-1)*R**k for k in range(d))
        fy=sum(k*L**(d-k)*R**(k-1) for k in range(1,d+1))
        de=x*w-y*z
        for at,val in ((2*i,w*raw+de*fx*U),(2*i+1,-z*raw+de*fx*V),
                       (2*j,-y*raw+de*fy*U),(2*j+1,x*raw+de*fy*V)):
            out[at]+=val
    return [expand(m*Q(1,(d+1)*(d+2))) for m in out]

def row(d):
    t=tri(d)
    return Matrix([[expand(t[i]-t[i+6]) for i in range(6)]])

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
