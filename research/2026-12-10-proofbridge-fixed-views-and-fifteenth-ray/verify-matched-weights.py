"""Exact rational replay for the matched-center and weight note."""
from fractions import Fraction as F
from math import comb

def add(a,b):
    return [(a[i] if i<len(a) else 0)+(b[i] if i<len(b) else 0)
            for i in range(max(len(a),len(b)))]

def scale(k,a): return [k*x for x in a]

def mul(a,b):
    c=[F(0)]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            c[i+j]+=x*y
    return c

def val(a,x):
    t=F(0)
    for v in reversed(a): t=t*x+v
    return t

def coeff(a): return sum(map(abs,a))

def deriv(a): return [j*a[j] for j in range(1,len(a))]

def kernel(j,r):
    if j%2: return F(0)
    i=j//2
    return F(comb(2*i,i),i+1)*r**(2*i)/4**i

def blur(a,r):
    return [sum((a[j]*comb(j,k)*kernel(j-k,r) for j in range(k,len(a))),F(0))
            for k in range(len(a))]

def inverse(r,k):
    T=[]
    for j in range(k+1):
        p=[F(0)]*j+[F(1)]
        a=p.copy()
        for q in range(1,j+1):
            a=add(a,scale(-comb(j,q)*kernel(q,r),T[j-q]))
        assert blur(a,r)==p
        T.append(a)
    return T

def mon(j): return [F(0)]*j+[F(1)]

def dot(a,b): return sum(x*y for x,y in zip(a,b))

def sub(a,b): return tuple(x-y for x,y in zip(a,b))

def det(a,b): return a[0]*b[1]-a[1]*b[0]

def norm2(a): return dot(a,a)

r=F(3,4)
directions=[(F(1),F(0)),(F(0),F(1)),(F(3,5),F(4,5)),(F(5,13),F(12,13))]
kappa=min(abs(det(a,b)) for i,a in enumerate(directions) for b in directions[i+1:])
assert kappa>0 and all(norm2(n)==1 for n in directions)
B=M=2; eta=F(3,4); gamma=kappa*eta/4; tau=gamma/(4*M); w=F(1,2)
assert gamma>0
A=[(F(-1),F(0)),(F(0),F(0)),(F(0),F(1))]
u=[F(1),F(100),F(10**6)]
eta2=eta**2
for a in A: assert norm2(a)<=B*B
assert all(norm2(sub(a,b))>=eta2 for i,a in enumerate(A) for b in A[i+1:])
d=2*len(A)-2; k=d+1
T=inverse(r,k); C=max(coeff(a) for a in T)
checks=spoiled=0
for j in range(1,8):
    h=F(j,10**60)
    A2=[(x+h*(i+1),y-h*(i+2)) for i,(x,y) in enumerate(A)]
    u2=[a+h*(i-1) for i,a in enumerate(u)]
    assert all(norm2(a)<=B*B for a in A2)
    assert all(norm2(sub(a,b))>=eta2 for i,a in enumerate(A2) for b in A2[i+1:])
    assert all(norm2(sub(a,b))<(gamma/4)**2 for a,b in zip(A,A2))
    assert min(u+u2)>=w
    views=[([dot(n,a) for a in A],[dot(n,a) for a in A2]) for n in directions]
    e=max(abs(sum(b*val(blur(mon(j),r),q)-a*val(blur(mon(j),r),p)
                  for a,b,p,q in zip(u,u2,P,Q)))
          for P,Q in views for j in range(k+1))
    assert C*e/w < (kappa*gamma/(32*M))**k
    for i,(a,b) in enumerate(zip(A,A2)):
        good=[j for j,(p,q) in enumerate(views) if all(abs(p[i]-p[l])>=gamma
               for l in range(len(A)) if i!=l)]
        assert len(good)>=2
        spoiled += len(directions)-len(good)
        for j in good:
            p,q=views[j]
            poly=[F(1)]
            for l in range(len(A)):
                if i==l: continue
                poly=mul(poly,[-p[l]/(2*M),F(1,2*M)])
                poly=mul(poly,[-q[l]/(2*M),F(1,2*M)])
            test=mul(poly,[-p[i]/(2*M),F(1,2*M)])
            for P in (poly,test):
                raw=[F(0)]
                for l,c in enumerate(P): raw=add(raw,scale(c,T[l]))
                assert blur(raw,r)==P and coeff(raw)<=C
            assert min(abs(val(poly,p[i])),abs(val(poly,q[i])))>=tau**d
            assert abs(u2[i]*val(poly,q[i])-u[i]*val(poly,p[i]))<=C*e
            assert u2[i]*abs(q[i]-p[i])*abs(val(poly,q[i]))<=2*M*C*e
            checks+=1
        assert norm2(sub(a,b)) <= (4*M*C*e/(kappa*w*tau**d))**2
        assert abs(u2[i]-u[i]) <= C*e/tau**d*(1+4*M*d/gamma*F(3,2)**d)

assert spoiled>0
linear=blur_checks=0
for s in range(2,9):
    k=2*s-1
    beta=[];alpha=[]
    for i in range(s):
        ell=[F(1)]
        for j in range(s):
            if j!=i: ell=mul(ell,[F(-j,i-j),F(1,i-j)])
        beta.append(ell[-1]**2)
        alpha.append(-2*val(deriv(ell),i)*beta[-1])
    assert all(b>0 for b in beta) and alpha[0]>0
    for j in range(k+1):
        f=mon(j); fp=deriv(f)
        assert sum(a*val(f,i)+b*val(fp,i) for i,(a,b) in enumerate(zip(alpha,beta)))==(j==k)
        linear+=1
        for y in (F(0),F(1,17),F(-3,85),F(12,221)):
            obs=[c*y**l for l,c in enumerate(blur(f,r))]
            obs1=deriv(obs)
            assert sum(a*val(obs,i)+b*val(obs1,i) for i,(a,b) in enumerate(zip(alpha,beta)))==(y**k if j==k else 0)
            blur_checks+=1
print({"local_matched_view_checks":checks,"spoiled_views_skipped":spoiled,"Hermite_identities":linear,
       "blurred_derivative_identities":blur_checks,"small_error_matching_fixture":7})
