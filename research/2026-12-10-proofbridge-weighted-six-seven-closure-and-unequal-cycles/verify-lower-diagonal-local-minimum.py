import sympy as s
from math import comb
a,b,U,V=s.symbols('a b U V')
P=[(1,0),(0,1),(-a,b),(-1,0),(0,-1),(a,-b)]
def det(u,v): return u[0]*v[1]-u[1]*v[0]
def intedge(f0,f1,i,j):
 return f0*s.Rational(1,2) if i+j==0 and f0==f1 else (f0*(i+1)+f1*(j+1))*s.Rational(1,(i+j+1)*(i+j+2))
def rows(d):
 rr=[0]*6
 for j in range(6):
  x,y=P[j]; z,w=P[(j+1)%6]; ex,ey=z-x,w-y
  m0=sum((x*U+y*V)**(d-k)*(z*U+w*V)**k*s.Rational(d-k+1,(d+1)*(d+2)) for k in range(d+1))
  m1=sum((x*U+y*V)**(d-k)*(z*U+w*V)**k*s.Rational(k+1,(d+1)*(d+2)) for k in range(d+1))
  for k,m in [(j,m0),((j+1)%6,m1)]:
   rr[2*(k%3)]+=ey*m;rr[2*(k%3)+1]-=ex*m
 return [s.Poly(s.expand(r),U,V) for r in rr]
M=s.Matrix([[p.coeff_monomial(U**(d-k)*V**k) for p in rows(d)] for d in [1,3] for k in range(d+1)])

from itertools import combinations
from fractions import Fraction as Q
from time import monotonic
x,y,z=s.symbols('x y z')
H=s.Matrix([(-1)**i*M.minor_submatrix(0,i).det(method='domain-ge') for i in range(6)])
P0=a+b-1;Q0=1+a-b;R0=1-a+b
S1=P0+Q0+R0
S2=P0*Q0+P0*R0+Q0*R0
S3=P0*Q0*R0
D=s.Poly(s.expand(40*S1**4*S2-360*S1**3*S3-48*S1*S2*S3-16*S3**2),a,b).primitive()[1].as_expr()
assert s.cancel(M.det(method='domain-ge')/D).is_polynomial(a,b)

F=s.expand(sum(poly.as_expr().subs({U:1,V:z})*v for poly,v in zip(rows(5),H)))
ca=s.symbols('ca')
quad=s.Poly(2*ca**2-ca-2,ca)
C=(Q(12807764064,10**10),Q(12807764065,10**10))
Z=[(Q(i,10**7),Q(j,10**7)) for i,j in
   [(2455315,2455317),(7519624,7519626),(13298535,13298537),(40727960,40727962)]]
def add(A,B):return (A[0]+B[0],A[1]+B[1])
def neg(A):return (-A[1],-A[0])
def sub(A,B):return add(A,neg(B))
def mul(A,B):
    vals=[x*y for x in A for y in B]
    return min(vals),max(vals)
def div(A,B):
    assert B[0]*B[1]>0
    return mul(A,(1/B[1],1/B[0]))
def scale(A,c):return mul(A,(c,c))
def sign(A):return A[0]>0 or A[1]<0
def ev(expr,Z):
    # Reduce in the exact c field and evaluate rectangular intervals.
    expr=s.Poly(expr.subs({a:ca,b:ca},simultaneous=True),z)
    vals=[]
    for i in range(expr.degree()+1):
        p=s.Poly(expr.nth(i),ca,domain=s.QQ).rem(quad)
        vals.append(add((Q(p.nth(0)),Q(p.nth(0))),scale(C,Q(p.nth(1)))))
    A=(Q(0),Q(0))
    for v in vals[::-1]:A=add(mul(A,Z),v)
    return A
N=(Q(0),Q(0))
Dsum=ev(s.diff(D,a)+s.diff(D,b),N)
mu=scale(div(ev(s.diff(D,a,2)-2*s.diff(D,a,b)+s.diff(D,b,2),N),Dsum),Q(-1,4))
Aprime=(Q(1,2),Q(1,2));Bprime=(Q(-1,2),Q(-1,2))
dp=[];ds=[]
for I in Z:
    Fz=ev(s.diff(F,z),I)
    jp=scale(div(ev(s.diff(F,a)-s.diff(F,b),I),Fz),Q(-1,2))
    dp.append(jp)
    t0=mul(ev(s.diff(F,z,2),I),mul(jp,jp))
    t1=mul(ev(s.diff(F,z,a)-s.diff(F,z,b),I),jp)
    t2=scale(ev(s.diff(F,a,2)-2*s.diff(F,a,b)+s.diff(F,b,2),I),Q(1,4))
    t3=mul(ev(s.diff(F,a)+s.diff(F,b),I),mu)
    ds.append(neg(div(add(add(t0,t1),add(t2,t3)),Fz)))
def logsecond(i,j):
    D=sub(Z[j],Z[i]);P=div(sub(dp[j],dp[i]),D)
    return sub(div(sub(ds[j],ds[i]),D),mul(P,P))
E=sub(add(logsecond(0,2),logsecond(1,3)),add(logsecond(0,1),logsecond(2,3)))
assert E[0]>1 and E[1]<2
print("PASS strict local minimum for lower diagonal quartet")
print("log-second exact enclosure displayed",float(E[0]),float(E[1]))
