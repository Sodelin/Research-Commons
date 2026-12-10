#!/usr/bin/env python3
"""Exact all-central odd tangent certificate; only integer, Fraction, and SymPy arithmetic."""
import sympy as s
from math import gcd as igcd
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
    return s.Poly(s.expand(P.subs({a:(x+s.Rational(5,2)+y)/2,b:(x+s.Rational(5,2)-y)/2},simultaneous=True)),x,y)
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
def cross(a,b,c,d):return (c-a)*(d-b)/((c-b)*(d-a))
def bounds(A,B,C,D):
    a,A0=A;b,B0=B;c,C0=C;d,D0=D
    # Exact endpoint extrema from monotonicity in each ordered root.
    return cross(A0,b,C0,d),cross(a,B0,c,D0)

bypos={}
for k,P in enumerate(coeff[2:]):
    for i,j,c in P:
        bypos.setdefault((i,j),[0]*6)[k]=c
def success(A,B,near):
    if not sign(enclose(coeff[1],A,B)):
        return False
    F=[enclose(p,A,B) for p in coeff[2:]]
    if not sign(F[-1]):return False
    cs=[l+h for l,h in F] # approximate midpoint is only an endpoint proposal
    def center_at(z):
        return sum(c*z**k*10000000000000**(5-k) for k,c in enumerate(cs))
    rs=[]
    for l,r in [(-21100000000000,-8000000000000),(1800000000000,3100000000000),(5000000000000,6800000000000),(7300000000000,10500000000000),(12500000000000,21600000000000)]:
        fl,fr=center_at(l),center_at(r)
        if fl*fr>=0:return False
        desired_left=1 if fl>0 else -1
        while r-l>1:
            m=(l+r)//2; fm=center_at(m)
            if not fm:l=r=m;break
            if fm*fl<0:r,fr=m,fm
            else:l,fl=m,fm
        rs.append(((l+r)//2,desired_left))

    Dpos={(i,j):v for i,j,v in coeff[0]}
    data=[]
    for i,j in sorted(set(bypos)|set(Dpos)):
        data.append((prod(A[i],B[j]),bypos.get((i,j),[0]*6),Dpos.get((i,j),0),
                     i*sum(prod(A[i-1],B[j])) if i else 0,
                     j*sum(prod(A[i],B[j-1])) if j else 0))
    dx=sum(dc*I for _,_,dc,I,J in data)
    dy=sum(dc*J for _,_,dc,I,J in data)
    def eval_at(q):
        z=int(q*10000000000000)
        powers=[z**k * 10000000000000**(5-k) for k in range(6)]
        lo=hi=0
        terms=[]
        for (L,H),cs,dc,I,J in data:
            c=sum(x*y for x,y in zip(cs,powers))
            if c>=0: lo+=c*L;hi+=c*H
            else: lo+=c*H;hi+=c*L
            terms.append((c,L,H,dc,I,J))
        got=sign((lo,hi))
        if got:return got
        if abs(dx)>=abs(dy):
            num,den=sum(c*I for c,L,H,dc,I,J in terms),dx
        else:
            num,den=sum(c*J for c,L,H,dc,I,J in terms),dy
        if not den:return 0
        d=igcd(num,den);num//=d;den//=d
        if den<0:num,den=-num,-den
        lo=hi=0
        for c,L,H,dc,I,J in terms:
            v=den*c-num*dc
            lo+=min(v*L,v*H);hi+=max(v*L,v*H)
        return sign((lo,hi))
    box=[]
    for x,d in rs:
        endpoints=[]
        for side in (-1,1):
            # Floor of the center bracket is only a proposal. Seek the
            # nearest exact witness independently on each side of each root.
            expect=d*(-side)
            for k in (1,2,4,8,16,32,64,128,256,512,1024,2048,4096,8192,16384,32768):
                q=Q(x+side*k,10000000000000)
                if eval_at(q)==expect:
                    endpoints.append(q)
                    break
            else:
                return False
        box.append(endpoints)
    if any(A[1]>=B[0] for A,B in zip(box,box[1:])): return False

    # Exclude the other four branches, and outside the near-diagonal
    # segment also exclude deletion-0 by a strict alpha0 cap comparison.
    threshold=Q(263931,100000)
    for j in range(5):
        if near and j==1:continue
        L,U=bounds(*(R for i,R in enumerate(box) if i!=j))
        if not max(U,L/(L-1))<threshold:return False
    if not near:return True
    # On the sole eligible maximizer segment, prove strict concavity
    # of log of deletion-1's larger cyclic ratio.
    Z=[R for i,R in enumerate(box) if i!=1]
    L,U=bounds(*Z)
    if L<=2:return False
    def add(A,B):return A[0]+B[0],A[1]+B[1]
    def neg(A):return -A[1],-A[0]
    def sub(A,B):return add(A,neg(B))
    def mul(A,B):
        r=[u*v for u in A for v in B]
        return min(r),max(r)
    def div(A,B):
        if B[0]*B[1]<=0:raise ArithmeticError
        return mul(A,(Q(1)/B[1],Q(1)/B[0]))
    def sc(A,c):return mul(A,(c,c))
    from math import prod as mprod
    def derivative(P,di,dj):
        return [(i-di,j-dj,c*mprod(range(i-di+1,i+1))*mprod(range(j-dj+1,j+1)))
                for i,j,c in P if i>=di and j>=dj]
    def Dv(di,dj):return enclose(derivative(coeff[0],di,dj),A,B)
    def FC(di,dj,dk):
        return [sc(enclose(derivative(coeff[2+k+dk],di,dj),A,B),
                   mprod(range(k+1,k+dk+1))) for k in range(6-dk)]
    def ev(C,R):
        z=(0,0)
        for I in C[::-1]:z=add(mul(z,R),I)
        return z
    try:
        Du=Dv(1,0)
        up=neg(div(Dv(0,1),Du))
        upp=neg(div(add(add(Dv(0,2),sc(mul(Dv(1,1),up),2)),
                    mul(Dv(2,0),mul(up,up))),Du))
        Fu,Fv,Fw=FC(1,0,0),FC(0,1,0),FC(0,0,1)
        Fuu,Fvv,Fuv=FC(2,0,0),FC(0,2,0),FC(1,1,0)
        Fuw,Fvw,Fww=FC(1,0,1),FC(0,1,1),FC(0,0,2)
        Zp=[];Zpp=[]
        for R in Z:
            fw=ev(Fw,R)
            zp=neg(div(add(ev(Fv,R),mul(ev(Fu,R),up)),fw))
            Zp.append(zp)
            T0=add(add(ev(Fvv,R),sc(mul(ev(Fuv,R),up),2)),
                   add(mul(ev(Fuu,R),mul(up,up)),mul(ev(Fu,R),upp)))
            T1=add(sc(mul(add(ev(Fvw,R),mul(ev(Fuw,R),up)),zp),2),
                   mul(ev(Fww,R),mul(zp,zp)))
            Zpp.append(neg(div(add(T0,T1),fw)))
        def logsecond(i,j):
            D=sub(Z[j],Z[i]);P=div(sub(Zp[j],Zp[i]),D)
            return sub(div(sub(Zpp[j],Zpp[i]),D),mul(P,P))
        def lgfirst(i,j):return div(sub(Zp[j],Zp[i]),sub(Z[j],Z[i]))
        F0=sub(add(lgfirst(0,2),lgfirst(1,3)),add(lgfirst(1,2),lgfirst(0,3)))
        return F0,bounds(*Z)
    except ArithmeticError:
        return False


# One-dimensional regular parametrization at tau=a-b by monotonicity
# of D(sigma,tau) in both coordinates on the relevant rectangle.
u,v=s.symbols('u v')
DD=s.expand(D.subs({a:(u+v)/2,b:(u-v)/2},simultaneous=True))
Du=s.Poly(s.diff(DD,u),v)
Dv=s.Poly(DD,v)
def pos(poly):
    f=s.Poly(poly.subs(u,x+s.Rational(11,5)),x)
    assert f.nth(0)>0 and all(c>0 for c in f.coeffs())
pos(Du.nth(0));pos(Du.nth(2)+Du.nth(4));pos(-Du.nth(4))
pos(2*Dv.nth(2)+4*Dv.nth(4));pos(-Dv.nth(4))
# Any relevant w is less than this bound; the corresponding cubic has
# derivative <0 at x=3/8, so its largest root p is >3/8, i.e. sigma>11/5.
W=Q(347757,10**7)
assert (45*W+2*W*W)/(5-6*W)<Q(21,64)
assert Q(8197490765,10**10)>Q(50,61)
# Endpoint tau=1/c1-1 is then <11/50. Since D_sigma>0, at most one
# sigma exists per tau, so the sorted shape arc is injectively parameterized.
PDD=s.Poly(DD,u,v).clear_denoms()[1]
cc=[(i,j,int(c)) for (i,j),c in PDD.terms()]
def dsign(u,v):
    U,Un=u.numerator,u.denominator
    V,Vn=v.numerator,v.denominator
    A=[U**i*Un**(6-i) for i in range(7)]
    B=[V**i*Vn**(4-i) for i in range(5)]
    return sum(c*A[i]*B[j] for i,j,c in cc)
assert dsign(Q(11,5),Q(11,50))<0 and dsign(Q(3),Q(0))>0
cache={}
def sigma(v):
    if v in cache:return cache[v]
    lo,hi=Q(11,5),Q(3)
    for i in range(64):
        mid=(lo+hi)/2
        q=dsign(mid,v)
        if q==0:lo=hi=mid;break
        if q>0:hi=mid
        else:lo=mid
    cache[v]=(lo,hi)
    return lo,hi
def cert():
    stack=[(Q(0),Q(3,1000),0),(Q(3,1000),Q(13,1000),0),(Q(13,1000),Q(11,50),0)]
    checks=0;maxd=0
    while stack:
        tl,th,d=stack.pop()
        maxd=max(maxd,d)
        sl=sigma(th)[0]; sh=sigma(tl)[1]
        A=powers(sl-Q(5,2),sh-Q(5,2));B=powers(tl,th)
        if success(A,B,tl>=Q(3,1000) and th<=Q(13,1000)):
            checks+=1
            if checks%500==0:print("progress",checks,maxd,flush=True)
            continue
        if d>=33:raise AssertionError((tl,th,sl,sh))
        ch=(tl+th)/2
        stack.extend([(tl,ch,d+1),(ch,th,d+1)])
    print("PASS unique interior upper endpoint cutoff",checks,maxd,flush=True)

def at(t):
    sl,sh=sigma(t)
    return success(powers(sl-Q(5,2),sh-Q(5,2)),powers(t,t),True)
lo=Q(736170,10**8);hi=Q(736173,10**8)
a,Rl=at(lo);b,Rh=at(hi)
assert a[0]>0>b[1]
m=(lo+hi)/2
M,RM=at(m)
tail=(hi-lo)/2*max(abs(M[0]),abs(M[1]))
assert tail<1
L=RM[0];H=RM[1]/(1-tail)
assert L>Q(263932159726,10**11) and H<Q(263932159728,10**11)
print("PASS stationary bracket and conditional concave maximum enclosure")
print("exact displayed max interval",float(L),float(H))
