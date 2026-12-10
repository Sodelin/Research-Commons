#!/usr/bin/env python3
"""Exact finite algebra for the affine-reflection central hexagon theorem."""
from itertools import combinations
from sympy import Matrix, Poly, QQ, Rational, expand, factor, invert, symbols

a,U,V=symbols("a U V")
P=((1,0),(0,1),(-a,a),(-1,0),(0,-1),(a,-a))

def orient(p,q,r):
    return factor((q[0]-p[0])*(r[1]-p[1])-(q[1]-p[1])*(r[0]-p[0]))

def gradient(d, paired=True, vertices=P, normal=(U,V)):
    """Moment coefficient row, via exact parameter integration on each edge."""
    n=6 if paired else 12
    row=[0]*n
    for i,p in enumerate(vertices):
        j=(i+1)%6
        q=vertices[j]
        dx,dy=(q[k]-p[k] for k in range(2))
        L,R=(sum(x*y for x,y in zip(w,normal)) for w in (p,q))
        den=(d+1)*(d+2)
        m0=sum(Rational(d-k+1,den)*L**(d-k)*R**k for k in range(d+1))
        m1=sum(Rational(k+1,den)*L**(d-k)*R**k for k in range(d+1))
        for m,k in ((m0,i),(m1,j)):
            if paired:
                k%=3
            row[2*k]+=dy*m
            row[2*k+1]-=dx*m
    return list(map(expand,row))

def coeff_rows(d):
    g=[Poly(f,U,V) for f in gradient(d)]
    return [[f.coeff_monomial(U**(d-j)*V**j) for f in g] for j in range(d+1)]

M=Matrix(coeff_rows(1)+coeff_rows(3))
q=2*a*a-a-2
r=20*a**3-11*a-2
assert expand(M.det(method="domain-ge")-(2*a-1)*(2*a+1)*q*r/18000)==0
assert {orient(P[i],P[j],P[k]) for i,j,k in combinations(range(6),3)} == {
    1, 2, 2*a, 2*a-1, 2*a+1
}
print("PASS all 20 strict CCW triples and exact determinant")

def reduce_mod(x,p):
    return Poly(expand(x),a,domain=QQ).rem(p).as_expr()

def gcd_over_algebraic_root(f,g,mod):
    # Convert Q[a]/(mod)[V] coefficients into coefficient lists in ascending V.
    def trim(p):
        while p and not p[-1]:
            p.pop()
        return p
    def coeffs(p):
        P=Poly(p,V)
        return trim([reduce_mod(P.nth(i),mod) for i in range(P.degree()+1)])
    def rem(p,q):
        p=p[:]
        inv=invert(q[-1],mod.as_expr(),a)
        while len(p)>=len(q):
            c=reduce_mod(p[-1]*inv,mod)
            shift=len(p)-len(q)
            for j,b in enumerate(q):
                p[j+shift]=reduce_mod(p[j+shift]-c*b,mod)
            trim(p)
        return p
    f,g=coeffs(f),coeffs(g)
    while g:
        f,g=g,rem(f,g)
    inv=invert(f[-1],mod.as_expr(),a)
    return sum(reduce_mod(x*inv,mod)*V**i for i,x in enumerate(f))

witnesses=(
    (q, (Rational(1,8)-5*a/4,7*a/4-Rational(3,8),
        7*a/4-Rational(3,8),Rational(1,8)-5*a/4,1,1),
     17*a/250+Rational(4,75), V+1),
    (r, (-11*a*a+8*a+Rational(9,4),-19*a*a+8*a+Rational(9,4),
         19*a*a-8*a-Rational(9,4),11*a*a-8*a-Rational(9,4),-1,1),
     2*a*a/625+17*a/12000-Rational(3,10000), V-1),
)




# Odd5 and odd7 at the strict quadratic diagonal witness, exactly in Q[a]/q.
p,h,minor,common=witnesses[0]
mod=Poly(p,a,domain=QQ)
F=[]
for d in (5,7):
    f=Poly(expand(sum(x*y for x,y in zip(gradient(d),h))),U,V)
    F.append([reduce_mod(f.coeff_monomial(U**(d-i)*V**i),mod) for i in range(d+1)])
S=[]
for d,B in zip((5,7),F):
    for j in range(12-d):
        S.append([0]*j+B+[0]*(11-d-j))
S=Matrix(S).T
assert S.shape==(12,12)

S=S[:9,:9]
P0=reduce_mod(S.det(method='domain-ge'),mod)
assert expand(P0+Rational(24801688103,1618781329686528)*a+
              Rational(814100894897,67988815846834176))==0
assert P0!=0
print("PASS odd 5/7 homogeneous 9-by-9 minor at the diagonal algebraic witness")

# The determinant invariant in arbitrary all-central shape coordinates.
b=symbols("b")
p,q,r=a+b-1,1+a-b,1-a+b
s1=p+q+r;s2=p*q+p*r+q*r;s3=p*q*r
D=Poly(40*s1**4*s2-360*s1**3*s3-48*s1*s2*s3-16*s3*s3,a,b).primitive()[1]
assert D.total_degree()==6
assert Poly(D.as_expr(),a).LC()==4
prime=71
assert all(prime%i for i in range(2,9))
F0=Poly(D.as_expr().subs(b,-3),a,modulus=prime)
assert F0==Poly(4*a**6-24*a**5-14*a**4+14*a**3-29*a**2+25*a-28,a,modulus=prime)
def ppow(f,k,mod):
    ans=Poly(1,a,modulus=prime)
    while k:
        if k%2:ans=(ans*f).rem(mod)
        f=(f*f).rem(mod);k//=2
    return ans
Z=Poly(a,a,modulus=prime)
assert F0.gcd(ppow(Z,prime**2,F0)-Z).degree()==0
assert F0.gcd(ppow(Z,prime**3,F0)-Z).degree()==0
# Any reducible degree-six polynomial has a factor of degree <=3;
# x^(p^2)-x excludes degrees 1,2 and x^(p^3)-x excludes 1,3.
print("PASS irreducibility certificate at b=-3 modulo 71")
