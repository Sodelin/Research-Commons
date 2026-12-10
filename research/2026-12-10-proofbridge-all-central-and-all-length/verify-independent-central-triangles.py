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


O=rows(1,1).col_join(rows(3,1))
p,q,r=a+b-1,1+a-b,1-a+b
s1,s2,s3=p+q+r,p*q+p*r+q*r,p*q*r
raw=40*s1**4*s2-360*s1**3*s3-48*s1*s2*s3-16*s3**2
T=Poly(raw,a,b).primitive()[1].as_expr()
odd_expected=-(a-b-1)*(a-b+1)*(a+b-1)*(a+b+1)*T/18000
assert expand(O.det(method="domain-ge")-odd_expected)==0
assert raw.subs({a:1,b:1})==-448

# All ordered triples confirm the cyclic strict model in the stated region.
def ori(A,B,C):return expand((B[0]-A[0])*(C[1]-A[1])-(B[1]-A[1])*(C[0]-A[0]))
assert {ori(*t) for t in combinations(points,3)}=={p,q,r,2,2*a,2*b,a+b+1}
E=rows(0,-1).col_join(rows(2,-1)).col_join(rows(4,-1)[[0,4],:])
want=-2*(a-1)*(a+1)*(a-b)*(b-1)*(b+1)*(a-b-1)*(a-b+1)*(a+b-1)**2*(a+b+1)*(a*a*b+a*b*b+3*a*b+a+b+1)/6075
assert expand(E.det(method="domain-ge")-want)==0
print("PASS independently differentiated signed triangles: all-central odd determinant, strict turns, invariant at affine-regular, even quartic minor")
