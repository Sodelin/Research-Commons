import sympy as S
t,r,h=S.symbols("t r h", positive=True) # first interval length 1, second h
W=1+(r-1)*t
def mom(k,j=1):
 return S.integrate(t**k*W**j,(t,0,1))+h*S.integrate((1+h*t)**k*(r*(1-t))**j,(t,0,1))
m=[S.factor(mom(k)) for k in range(4)]
c=S.factor(m[0]**2*m[3]-3*m[0]*m[1]*m[2]+2*m[1]**3)
d=S.factor(m[0]*mom(1,3)-m[1]*mom(0,3))
c=S.fraction(c)[0]; d=S.fraction(d)[0]

T=-2160*h*(h-1)**2*(h+1)**15*(h*h+h-1)*(5*h**6+15*h**5+223*h**4+921*h**3+1509*h**2+1112*h+320)
assert S.expand(S.resultant(c,d,r)-T)==0
assert S.gcd(c.subs(h,1),d.subs(h,1))==1
Q=h*h+h-1
rem=lambda a:S.rem(a,Q,h)
L=2*((53284*h+86217)*r-(86217*h+139501))
sequence=S.subresultants(c,d,r)
assert S.expand(sequence[-1]-T)==0
assert S.expand(rem(sequence[-2])-L)==0
assert rem(L.subs(r,1+h))==0
assert rem(c.subs(r,1+h))==0==rem(d.subs(r,1+h))
a,b=S.symbols("a b", positive=True)
# Arbitrary quadrilateral sent by an affine map to a diagonal chart
# (-a,0),(0,-1),(b,0),(0,t), a,b,t>0. Its x marginal is a triangular hat.
A=[S.integrate((-a*t)**k*(1-t),(t,0,1))*a+
   S.integrate(( b*t)**k*(1-t),(t,0,1))*b for k in range(4)]
assert S.simplify(A[3]/A[0]-3*A[1]*A[2]/A[0]**2+2*A[1]**3/A[0]**3-(b-a)*(a+2*b)*(2*a+b)/270)==0
assert S.integrate(2*(1-t)*(t-S.Rational(1,3))**3,(t,0,1))==S.Rational(1,135)
print("PASS exact reflection-symmetric pentagon resultant, golden root, quadrilateral and triangle moments")
