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
for mod,h,minor,gcd in witnesses:
    mod=Poly(mod,a,domain=QQ)
    assert mod.is_irreducible
    assert all(reduce_mod(x,mod)==0 for x in M*Matrix(h))
    assert reduce_mod(M.minor_submatrix(0,5).det(method="domain-ge"),mod)==minor
    assert minor!=0 and mod.count_roots(Rational(1,2))==1
    F=[]
    for d in (5,7):
        univ=Poly(expand(sum(x*y for x,y in zip(gradient(d),h))).subs(U,1),V)
        inf=reduce_mod(univ.nth(d),mod)
        assert inf!=0 # projective evaluation at U=0,V=1
        F.append(univ.as_expr())
    assert gcd_over_algebraic_root(*F,mod)==gcd
    print("PASS exceptional factor",mod.as_expr(),"with common projective root",gcd,"= 0")

# Exact sharp size on the two exhibited perturbation pairs: through degree 4
# even differences vanish, and an odd degree-1 difference has nonzero t^3 term.
t=symbols("t")
for (mod,h,_,_),cubic in zip(witnesses,(
    79*a/48+Rational(37,96),
    356*a*a/3-3544*a/75-Rational(341,25)
)):
    mod=Poly(mod,a,domain=QQ)
    X=[tuple(z+t*v for z,v in zip(x,h[2*(i%3):2*(i%3)+2]))
       for i,x in enumerate(P)]
    moment1=0
    for i,p in enumerate(X):
        q=X[(i+1)%6]
        moment1+=(p[0]*q[1]-p[1]*q[0])*(p[0]+q[0])/6
    assert reduce_mod(expand(moment1).coeff(t,1),mod)==0
    assert reduce_mod(expand(moment1).coeff(t,3),mod)==cubic!=0
    print("PASS exact nonzero cubic order for a degree-1 moment")

# Distinct from transverse/collision and common-adjacent cases: all four rays
# are untied, and opposite vertices 0 and 3 are extrema in all four.
def fixture(A,B):
    C=tuple(y-x for x,y in zip(A,B))
    X=(A,B,C)+tuple(tuple(-v for v in p) for p in (A,B,C))
    assert all(orient(X[i],X[j],X[k])>0 for i,j,k in combinations(range(6),3))
    S=((1,0),(0,1),(2,1),(-1,2))
    scores=[tuple(sum(u*v for u,v in zip(n,x)) for x in X) for n in S]
    assert all(row.index(max(row))==0 and row.index(min(row))==3 for row in scores)
    return X,S,sum(len(set(row))<6 for row in scores)

def rank_mod(A,p):
    B=[[int(Rational(x).p)*pow(int(Rational(x).q),-1,p)%p for x in row] for row in A]
    rank=0
    for j in range(len(B[0])):
        k=next((k for k in range(rank,len(B)) if B[k][j]),None)
        if k is None:
            continue
        B[rank],B[k]=B[k],B[rank]
        x=pow(B[rank][j],-1,p)
        B[rank]=[x*y%p for y in B[rank]]
        for k in range(rank+1,len(B)):
            x=B[k][j]
            B[k]=[(y-x*z)%p for y,z in zip(B[k],B[rank])]
        rank+=1
    return rank

for B,want_ties in [((51,31),0),((50,31),1)]:
    X,S,ties=fixture((100,60),B)
    assert ties==want_ties
    J=[gradient(d,False,X,n) for n in S for d in range(9)]
    assert rank_mod(J,1000003)==12
    print("PASS strict physical fixture, collided views =",ties,", full rank 12 mod 1000003")

# Gardner's projective quartet has cyclic sorted cross ratios 5 and 5/4.
# Exact interval enclosure of all four-subsets of the exceptional quintic roots.
I=lambda x,y:(Rational(x,1000),Rational(y,1000))
def ratio_bounds(A,B,C,D):
    a,A0=A;b,B0=B;c,C0=C;d,D0=D
    return ((c-A0)*(d-B0)/((C0-b)*(D0-a)),
            (C0-a)*(D0-b)/((c-B0)*(d-A0)))
for (poly,h,_,_),(a_bracket,V_brackets) in zip(witnesses,[
    ((128077,128078), [I(-1000,-1000),I(245,246),I(751,753),I(1329,1331),I(4072,4074)]),
    ((81974,81975), [I(-2817,-2814),I(-356,-354),I(339,341),I(1000,1000),I(2943,2946)])
]):
    A,B=[Rational(x,100000) for x in a_bracket]
    F=Poly(expand(sum(x*y for x,y in zip(gradient(5),h))).subs(U,1),V)
    mod=Poly(poly,a,domain=QQ)
    assert mod.eval(A)*mod.eval(B)<0 and A>Rational(1,2)
    for L,R in V_brackets:
        if L==R:
            assert reduce_mod(F.eval(L),mod)==0
            continue
        signs=[]
        for Z in (L,R):
            G=Poly(reduce_mod(F.eval(Z),mod),a)
            assert G.eval(A)*G.eval(B)>0 and G.count_roots(A,B)==0
            signs.append(G.eval(A))
        assert signs[0]*signs[1]<0
    for x in combinations(V_brackets,4):
        lo,hi=ratio_bounds(*x)
        assert Rational(3,2)<lo<hi<3
    print("PASS exact odd quintic Gardner cross-ratio exclusion",poly)

# Even parity (opposite-negative velocities); interpolate degree 0 and 2.
def even_coeff(d):
    g=gradient(d,False)
    g=[Poly(g[i]-g[i+6],U,V) for i in range(6)]
    return Matrix([[f.coeff_monomial(U**(d-j)*V**j) for f in g] for j in range(d+1)])
def form(c,d):
    return sum(v*U**(d-j)*V**j for j,v in enumerate(c))
u,v,w,x,y,t=symbols("u v w x y t")
Hplus=Matrix([u,v,v,u,w,-w]).jacobian((u,v,w))
Hminus=Matrix([u,v,-v,-u,w,w]).jacobian((u,v,w))
E=even_coeff(0).col_join(even_coeff(2))
assert expand((E*Hplus)[:3,:].det()-4*(a-1)*(2*a+1)/9)==0
K=Matrix.hstack(*(E*Hminus).nullspace())
G=even_coeff(4)*Hminus*K
assert expand(factor(G[:2,:].det())*(225*(2*a*a+3*a+2))-
              4*(a-1)*(a+1)*(2*a-1)*(2*a+1)**2)==0
for j in range(2):
    P=Poly(form(G[:,j],4),U,V)
    assert expand(P.as_expr()+P.as_expr().xreplace({U:V,V:U}))==0
print("PASS symbolic even regular-exception reconstruction")

# The regular-affine point a=1.
Kp=Hplus*Matrix.hstack(*(E*Hplus).subs(a,1).nullspace())
Km=Hminus*Matrix.hstack(*(E*Hminus).subs(a,1).nullspace())
assert Kp.cols==1 and Km.cols==2
G=even_coeff(4).subs(a,1)
Fplus=4*U**4+25*U**3*V-66*U**2*V**2+25*U*V**3+4*V**4
Fminus=-(U**2-V**2)*(4*U**2-19*U*V+4*V**2)
assert expand(form(G*Kp[:,0],4)-2*Fplus/45)==0
assert expand(form(G*Km[:,0],4)-2*Fminus/105)==0
assert expand(form(G*Km[:,1],4)-4*Fminus/105)==0
def invariants(F):
    A,B,C,D,E=[Poly(F,U,V).coeff_monomial(U**(4-j)*V**j) for j in range(5)]
    return (12*A*E-3*B*D+C*C,
            72*A*C*E+9*B*C*D-27*A*D*D-27*B*B*E-2*C*C*C)
atest,btest,ctest,dtest,etest=symbols("A B C D E")
quartic=form([atest,btest,ctest,dtest,etest],4)
assert [expand(p-q) for p,q in zip(invariants(quartic.subs(U,U+t*V)),invariants(quartic))]==[0,0]
I,J=map(factor,invariants(x*Fplus+y*Fminus))
assert expand(I-891*(3*x*x+y*y))==expand(J+7290*x*(x-y)*(x+y))==0
assert 7290**2<891**3
Q=U*V*(U-2*V)*(2*U+V)
assert invariants(Q)==(21,162) and 162**2>21**3
assert expand(form(even_coeff(6).subs(a,1)*(Km[:,1]-2*Km[:,0]),6)-
              Rational(3,14)*U*V*(U-2*V)*(U-V)*(U+V)*(2*U-V))==0

def cross(A,B,C,D):
    def det(p,q): return p[0]*q[1]-p[1]*q[0]
    return Rational(det(A,C)*det(B,D),det(B,C)*det(A,D))
S=((1,-2),(1,0),(2,1),(0,1))
assert cross(*S)==5 and cross(*(S[1:]+S[:1]))==Rational(5,4)
R=((1,-1),(1,0),(2,1),(1,1),(1,2),(0,1))
assert {cross(*s) for s in combinations(R,4)}=={
    Rational(4,3),Rational(3,2),2,3,4
}
print("PASS regular-affine quartic invariant and sextic projective root check")
