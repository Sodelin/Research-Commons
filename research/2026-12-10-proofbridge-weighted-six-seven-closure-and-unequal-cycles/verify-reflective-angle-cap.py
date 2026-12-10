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


from sympy import cancel
s0=symbols("s0")
sw=(45*s0+2*s0**2)/(5-6*s0)
D=sw**2-4*sw**3-4*s0-27*s0**2+18*sw*s0
d0=2*s0**2-29*s0+1
d1=4*s0**3-560*s0**2-3575*s0+125
assert cancel(D-4*s0*d0*d1/(6*s0-5)**3)==0
Tb=((Rational(345651,10**7),Rational(345652,10**7)),
    (Rational(347756,10**7),Rational(347757,10**7)))
for f,(L,H) in zip([d0,d1],Tb):
    f=Poly(f,s0)
    assert f.eval(L)*f.eval(H)<0
    assert f.count_roots(0,Rational(1,27))==1
assert Tb[0][1]<Tb[1][0]

Ab=[(12807764064,12807764065),(8197490765,8197490766)]
Zb=[
 [(-10000000,-10000000),(2455315,2455317),(7519624,7519626),
  (13298535,13298537),(40727960,40727962)],
 [(-28156028,-28156026),(-3551638,-3551636),(3396605,3396607),
  (10000000,10000000),(29441158,29441160)]
]
endpoints=[]
for i,(f,h,minor,gcd) in enumerate(witnesses):
    mod=Poly(f,a,domain=QQ)
    L,H=[Rational(x,10**10) for x in Ab[i]]
    assert mod.eval(L)*mod.eval(H)<0 and mod.count_roots(Rational(1,2))==1
    c=(2*a-1)/(2*a+1)**3
    pn=Poly(cancel([d0,d1][i].subs(s0,c)).as_numer_denom()[0],a,domain=QQ)
    assert pn.rem(mod).is_zero
    # c(a) is increasing for a<1 and decreasing for a>1.
    cv=[c.subs(a,x) for x in (L,H)]
    assert Tb[i][0]<min(cv)<=max(cv)<Tb[i][1]
    assert (i==0 and L>1) or (i==1 and H<1)
    F=Poly(expand(sum(x*y for x,y in zip(gradient(5),h))).subs(U,1),V)
    assert F.degree()==5 and reduce_mod(F.nth(5),mod)!=0
    R=[tuple(Rational(x,10**7) for x in pair) for pair in Zb[i]]
    for z0,z1 in R:
        P0=Poly(reduce_mod(F.eval(z0),mod),a)
        if z0==z1:
            assert P0.is_zero
        else:
            P1=Poly(reduce_mod(F.eval(z1),mod),a)
            assert P0.count_roots(L,H)==P1.count_roots(L,H)==0
            assert P0.eval(L)*P0.eval(H)>0 and P1.eval(L)*P1.eval(H)>0
            assert P0.eval(L)*P1.eval(L)<0
    assert all(R[j][1]<R[j+1][0] for j in range(4))
    if i==0:
        assert R[0][0]>-2
    else:
        # Transformed angle w=2/(1+2a(1-z)) has its pole between last two.
        assert R[-2][1]<1+1/(2*H)<=1+1/(2*L)<R[-1][0]
    endpoints.append(R)

def cyclic_ratio_bounds(R,delete):
    (a,A),(b,B),(c,C),(d,D)=[I for i,I in enumerate(R) if i!=delete]
    m=(c-A)*(d-B)/((C-b)*(D-a))
    M=(C-a)*(D-b)/((c-B)*(d-A))
    if M<2:
        return M/(M-1),m/(m-1)
    assert m>2
    return m,M

alpha0=cyclic_ratio_bounds(endpoints[0],0)
alpha1=cyclic_ratio_bounds(endpoints[0],1)
beta0=cyclic_ratio_bounds(endpoints[1],4) # cyclic reorder old roots (4,0,1,2,3)
beta1=cyclic_ratio_bounds(endpoints[1],0)
assert alpha0[1]<Rational(25923,10000)
assert Rational(26392,10000)<alpha1[0]
assert alpha0[1]<beta1[0]<beta1[1]<beta0[0]<beta0[1]<alpha1[0]
print("PASS singular-arc endpoints, exact angular root isolation, and overlapping bad-ratio intervals")
for label,br in [('alpha0',alpha0),('beta1',beta1),('beta0',beta0),('alpha1',alpha1)]:
    print(label,*(x.evalf(12) for x in br))

# The other three deletion paths meet the union already covered by j=0,1.
# At the right endpoint sorted canonical roots are the old cycle (4,0,1,2,3),
# so canonical deletions j=2,3,4 use old deletion indices 1,2,3.
for j in (1,2,3):
    lo,hi=cyclic_ratio_bounds(endpoints[1],j)
    assert Rational(25923,10000)<lo<=hi<Rational(26392,10000)
print("PASS all five continuous quartet images overlap")

# Every quartet at either reflective end lies below the strict interior witness.
for R in endpoints:
    for j in range(5):
        lo,hi=cyclic_ratio_bounds(R,j)
        assert hi<Rational(263927,10**5)
print("PASS every diagonal-endpoint quartet lies below 2.63927")
