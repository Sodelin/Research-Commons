import sympy as s
from math import comb
a,b,U,V=s.symbols('a b U V')
P=[(1,0),(0,1),(-a,b),(-1,0),(0,-1),(a,-b)]
def det(u,v): return u[0]*v[1]-u[1]*v[0]
def intedge(f0,f1,i,j):
 return f0*s.Rational(1,2) if i+j==0 and f0==f1 else (f0*(i+1)+f1*(j+1))*s.Rational(1,(i+j+1)*(i+j+2))
def rows(d, parity=1):
 rr=[0]*6
 for j in range(6):
  x,y=P[j]; z,w=P[(j+1)%6]; ex,ey=z-x,w-y
  m0=sum((x*U+y*V)**(d-k)*(z*U+w*V)**k*s.Rational(d-k+1,(d+1)*(d+2)) for k in range(d+1))
  m1=sum((x*U+y*V)**(d-k)*(z*U+w*V)**k*s.Rational(k+1,(d+1)*(d+2)) for k in range(d+1))
  for k,m in [(j,m0),((j+1)%6,m1)]:
   rr[2*(k%3)]+=(parity if k>=3 else 1)*ey*m;rr[2*(k%3)+1]-=(parity if k>=3 else 1)*ex*m
 return [s.Poly(s.expand(r),U,V) for r in rr]


def r(d):
 return s.Matrix([[p.coeff_monomial(U**(d-k)*V**k) for p in rows(d,-1)] for k in range(d+1)])
E=r(0).col_join(r(2))

F=r(4)
minor=E.col_join(F[[0,4],:]).det(method="domain-ge")
want=-2*(a-1)*(a+1)*(a-b)*(b-1)*(b+1)*(a-b-1)*(a-b+1)*(a+b-1)**2*(a+b+1)*(a*a*b+a*b*b+3*a*b+a+b+1)/6075
assert s.expand(minor-want)==0
print("PASS universal nonreflective even degree-four minor")
