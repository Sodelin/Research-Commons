#!/usr/bin/env python3
"""Exact all-central odd tangent certificate; only integer, Fraction, and SymPy arithmetic."""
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
assert s.expand(s.cancel(M.det(method='domain-ge')/D)+
                (a-b-1)*(a-b+1)*(a+b-1)*(a+b+1)/18000)==0
F=s.Poly(s.expand(sum(poly.as_expr()*v for poly,v in zip(rows(5),H))),U,V)
F6=[s.Poly(F.as_expr().subs({U:1-z/2,V:z}),z).nth(i) for i in range(6)]
print("CAS construction done",flush=True)


def shifted(P):
    return s.Poly(s.expand(P.subs({a:x+s.Rational(5,4),b:y+s.Rational(5,4)},simultaneous=True)),x,y)
raw=[shifted(f) for f in [D,H[5]]+F6]
scale=s.ilcm(1,*[co.q for ph in raw for co in ph.coeffs()])
coeff=[[(i,j,int(v*scale)) for (i,j),v in ph.terms()] for ph in raw]
N=max(max(max(i,j) for i,j,v in q) for q in coeff)
print("shifted degrees",N,[len(q) for q in coeff],flush=True)

UNIT=1<<100
def floors(x): return x.numerator*UNIT//x.denominator
def ceils(x): return -((-x.numerator*UNIT)//x.denominator)
def powers(lo,hi):
    res=[(UNIT,UNIT)]
    for i in range(1,N+1):
        L,H=lo**i,hi**i
        res.append((floors(min(L,H,0) if lo<=0<=hi else min(L,H)),ceils(max(L,H))))
    return res
def prod(A,B):
    u,v=A;x,y=B
    L,H=min(u*x,u*y,v*x,v*y),max(u*x,u*y,v*x,v*y)
    return L//UNIT,-((-H)//UNIT)
def enclose(P,ax,bx):
    lo=hi=0
    for i,j,c in P:
        L,H=prod(ax[i],bx[j])
        if c>=0: lo+=c*L;hi+=c*H
        else: lo+=c*H;hi+=c*L
    return lo,hi
def sign(I):
    return 1 if I[0]>0 else -1 if I[1]<0 else 0
def poly_eval(F,q):
    ans=(Q(0),Q(0))
    for C in reversed(F):
        a,b=ans
        if q<0: a,b=b,a
        ans=(a*q+C[0],b*q+C[1])
    return ans
def bounds(A,B,C,D):
    a,A0=A;b,B0=B;c,C0=C;d,D0=D
    return ((c-A0)*(d-B0)/((C0-b)*(D0-a)),
            (C0-a)*(D0-b)/((c-B0)*(d-A0)))

bypos={}
for k,P in enumerate(coeff[2:]):
    for i,j,c in P:
        bypos.setdefault((i,j),[0]*6)[k]=c
def success(A,B):
    if not sign(enclose(coeff[1],A,B)):
        return False
    F=[enclose(p,A,B) for p in coeff[2:]]
    if not sign(F[-1]):return False
    cs=[l+h for l,h in F] # approximate midpoint is only an endpoint proposal
    def center_at(z):
        return sum(c*z**k*10000000000**(5-k) for k,c in enumerate(cs))
    rs=[]
    for l,r in [(-21100000000,-8000000000),(1800000000,3100000000),(5000000000,6800000000),(7300000000,10500000000),(12500000000,21600000000)]:
        fl,fr=center_at(l),center_at(r)
        if fl*fr>=0:return False
        desired_left=1 if fl>0 else -1
        while r-l>1:
            m=(l+r)//2; fm=center_at(m)
            if not fm:l=r=m;break
            if fm*fl<0:r,fr=m,fm
            else:l,fl=m,fm
        rs.append(((l+r)//2,desired_left))
    data=[(prod(A[i],B[j]),cs) for (i,j),cs in bypos.items()]
    def eval_at(q):
        z=int(q*10000000000)
        powers=[z**k * 10000000000**(5-k) for k in range(6)]
        lo=hi=0
        for (L,H),cs in data:
            c=sum(x*y for x,y in zip(cs,powers))
            if c>=0: lo+=c*L;hi+=c*H
            else: lo+=c*H;hi+=c*L
        return sign((lo,hi))
    box=[]
    for x,d in rs:
        endpoints=[]
        for side in (-1,1):
            # Floor of the center bracket is only a proposal. Seek the
            # nearest exact witness independently on each side of each root.
            expect=d*(-side)
            for k in (1,2,3,4,6,8,12,16,24,32,48,64,96,144):
                q=Q(x+side*k,10000000000)
                if eval_at(q)==expect:
                    endpoints.append(q)
                    break
            else:
                return False
        box.append(endpoints)
    if any(A[1]>=B[0] for A,B in zip(box,box[1:])): return False
    return box

def cert():
    m=Q(-1,4);M=Q(7,20)
    stack=[(m,M,m,M,0)]
    passes=[0,0,0];depth=0
    while stack:
        al,ah,bl,bh,d=stack.pop();depth=max(depth,d)
        if ah<bl:passes[0]+=1;continue
        A=powers(al,ah);B=powers(bl,bh)
        if sign(enclose(coeff[0],A,B)):passes[1]+=1;continue
        if success(A,B):passes[2]+=1;continue
        if d>=36:
            raise AssertionError(("unresolved box",al,ah,bl,bh))
        if ah-al>=bh-bl:
            h=(al+ah)/2
            stack.extend([(al,h,bl,bh,d+1),(h,ah,bl,bh,d+1)])
        else:
            h=(bl+bh)/2
            stack.extend([(al,ah,bl,h,d+1),(al,ah,h,bh,d+1)])
    print('PASS exact interval cover',passes,'depth',depth,flush=True)

w=Q(3456554,10**8)
wlo=Q(345651,10**7)
whi=Q(347756,10**7)
assert wlo < w < whi
w=s.Rational(w.numerator,w.denominator)
ss=(45*w+2*w*w)/(5-6*w)
cubic=s.Poly(z**3-z**2+ss*z-w,z)
RR=cubic.intervals(eps=s.Rational(1,10**22))
assert len(RR)==3 and [mult for _,mult in RR]==[1,1,1]
(r,R),(q,Q0),(p,P)= [I for I,_ in RR]
assert 0<r<R<q<Q0<p<P<1
aa=[(p+q)/(Q0+R),(P+Q0)/(q+r)]
bb=[(p+r)/(Q0+R),(P+R)/(q+r)]
al,ah=[Q(int(x.p),int(x.q))-Q(5,4) for x in aa]
bl,bh=[Q(int(x.p),int(x.q))-Q(5,4) for x in bb]
BR=success(powers(al,ah),powers(bl,bh))
assert BR
L,U=bounds(*(I for j,I in enumerate(BR) if j!=1))
assert L>Q(2639321,10**6)
print("PASS strict interior witness with R_1 > 2.639321")
print(f"exact certified numerical presentation: [{float(L):.13g}, {float(U):.13g}]")
