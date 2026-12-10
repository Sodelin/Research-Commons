#!/usr/bin/env python3
"""Exact all-central odd tangent certificate; only integer, Fraction, and SymPy arithmetic."""
import sympy as s
from math import comb as binom, gcd as igcd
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
G=s.Poly(s.expand(sum(poly.as_expr()*v for poly,v in zip(rows(7),H))),U,V)
G8=[s.Poly(G.as_expr().subs({U:1-z/2,V:z}),z).nth(i) for i in range(8)]
print("CAS construction done",flush=True)


def shifted(P):
    return s.Poly(s.expand(P.subs({a:x+s.Rational(5,4),b:y+s.Rational(5,4)},simultaneous=True)),x,y)
raw=[shifted(f) for f in [D,H[5]]+F6+G8]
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
for k,P in enumerate(coeff[2:8]):
    for i,j,c in P:
        bypos.setdefault((i,j),[0]*6)[k]=c
Gpos={}
for k,P in enumerate(coeff[8:]):
    for i,j,c in P:
        Gpos.setdefault((i,j),[0]*8)[k]=c
Dpos={(i,j):v for i,j,v in coeff[0]}
allpos=set(bypos)|set(Gpos)|set(Dpos)
both=[(ij,bypos.get(ij,[0]*6),Gpos.get(ij,[0]*8),Dpos.get(ij,0)) for ij in allpos]
def success(A,B):
    if not sign(enclose(coeff[1],A,B)):
        return False
    F=[enclose(p,A,B) for p in coeff[2:8]]
    if not sign(F[-1]):return False
    cs=[l+h for l,h in F] # approximate midpoint is only an endpoint proposal
    def center_at(z):
        return sum(c*z**k*10000**(5-k) for k,c in enumerate(cs))
    rs=[]
    for l,r in [(-21100,-8000),(1800,3100),(5000,6800),(7300,10500),(12500,21600)]:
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
        z=int(q*10000)
        powers=[z**k * 10000**(5-k) for k in range(6)]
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
                q=Q(x+side*k,10000)
                if eval_at(q)==expect:
                    endpoints.append(q)
                    break
            else:
                return False
        box.append(endpoints)
    if any(A[1]>=B[0] for A,B in zip(box,box[1:])): return False

    G=[enclose(p,A,B) for p in coeff[8:]]
    def away(k):
        anchor=rs[k][0]
        l,r=box[k]
        T=10000;z=Q(anchor,T);dz=max(abs(z-l),abs(z-r))
        wp=[anchor**i*T**(7-i) for i in range(8)]
        dp=[0]+[i*anchor**(i-1)*T**(8-i) for i in range(1,8)]
        # Exact ratio of midpoint estimates, solely a trial coefficient.
        cn=sum((l+h)*w for (l,h),w in zip(G,dp))
        cd=sum((l+h)*w for (l,h),w in zip(F,dp))
        if not cd:return False
        d=igcd(cn,cd);cn//=d;cd//=d
        if cd<0:cn,cd=-cn,-cd
        C=[]
        ax=ay=dx=dy=0
        for (i,j),fs,gs,dc in both:
            c0=cd*sum(x*y for x,y in zip(gs,wp))-cn*sum(x*y for x,y in zip(fs,wp))
            c1=cd*sum(x*y for x,y in zip(gs,dp))-cn*sum(x*y for x,y in zip(fs,dp))
            C.append((c0,c1,dc,prod(A[i],B[j])))
            if i:
                mid=sum(prod(A[i-1],B[j]))*i
                ax+=c0*mid;dx+=dc*mid
            if j:
                mid=sum(prod(A[i],B[j-1]))*j
                ay+=c0*mid;dy+=dc*mid
        if abs(dx)>=abs(dy):an,ad=ax,dx
        else:an,ad=ay,dy
        if not ad:an,ad=0,1
        g=igcd(an,ad);an//=g;ad//=g
        if ad<0:an,ad=-an,-ad
        lo=hi=slo=shi=0
        for c0,c1,dc,(low,high) in C:
            c=c0*ad-dc*an
            lo+=min(c*low,c*high);hi+=max(c*low,c*high)
            slo+=min(c1*low,c1*high);shi+=max(c1*low,c1*high)
        J=max(abs(l),abs(r))
        # Tail bound from the second derivative on the complete root interval.
        U2=0
        for i,(L,H) in enumerate(G):
            if i>=2:U2+=cd*max(abs(L),abs(H))*i*(i-1)*J**(i-2)
        for i,(L,H) in enumerate(F):
            if i>=2:U2+=abs(cn)*max(abs(L),abs(H))*i*(i-1)*J**(i-2)
        error=ad*(dz*max(abs(slo),abs(shi)) + dz**2*U2*T**7/2)
        return lo>error or hi< -error
    count=0
    for k in (1,4,0,2,3):
        count+=away(k)
        if count>=2:return True
    return False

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
        if sum(passes)%1000==0 and sum(passes):
            print('progress',passes,depth,flush=True)
        if d>=44:
            raise AssertionError(("unresolved box",al,ah,bl,bh))
        if ah-al>=bh-bl:
            h=(al+ah)/2
            stack.extend([(al,h,bl,bh,d+1),(h,ah,bl,bh,d+1)])
        else:
            h=(bl+bh)/2
            stack.extend([(al,ah,bl,h,d+1),(al,ah,h,bh,d+1)])
    print('PASS exact interval cover',passes,'depth',depth,flush=True)
cert()
