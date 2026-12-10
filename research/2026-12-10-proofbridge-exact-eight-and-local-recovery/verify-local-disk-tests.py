"""Exact rational brackets for the fixed cusp-test matrix and an example q."""
from fractions import Fraction as F
from math import isqrt

P=2**64

def sqrt_bracket(x):
    n,d=x.numerator*P*P,x.denominator
    a=isqrt(n//d)
    assert a*a*d<=n<(a+1)*(a+1)*d
    return F(a,P),F(a+1,P)

def plus(x,y): return x[0]+y[0],x[1]+y[1]

def scale(c,x):
    vals=[c*t for t in x]
    return min(vals),max(vals)

def times(x,y):
    vals=[a*b for a in x for b in y]
    return min(vals),max(vals)

def div(x,y):
    assert not y[0]<=0<=y[1]
    return times(x,(1/y[1],1/y[0]))

def pair(a,b,k):
    ell=b-a
    nodes=[a,a+ell/4,a+3*ell/4,b]
    signs=[-1,2,-2,1]
    z=(F(0),F(0))
    for c,x in zip(signs,nodes):
        primitive=scale(F(2,3)*x if k==0 else -1,sqrt_bracket(x))
        z=plus(z,scale(c,primitive))
    return z

I=[(F(1),F(5,4)),(F(7,4),F(2))]
u,v=[pair(a,b,0) for a,b in I],[pair(a,b,1) for a,b in I]
assert all(t[1]<0 for t in u+v)
r1,r2=div(v[0],u[0]),div(v[1],u[1])
assert r1[0]>=F(6,5) and r2[1]<=F(6,7)
det=plus(times(u[0],v[1]),scale(-1,times(u[1],v[0])))
assert det[1]<0
num=sum(max(map(abs,t)) for t in u+v)
j_upper=num/(-det[1])
int_J=(j_upper.numerator+j_upper.denominator-1)//j_upper.denominator
assert 0<int_J<10**7
# Optional explicit rational q for an example m=2 and kappa=1/2.
A=1+2/F(1,2);m=2;q=F(1,2**20)
assert A*int_J*(8+3*m)*q*q<=F(1,2)
print({"matrix_ratio_lower_scaled_1e6":int(r1[0]*10**6),
       "matrix_ratio_upper_scaled_1e6":-int(-r2[1]*10**6)+1,
       "inverse_norm_safe_integer":int_J,
       "test_intervals":2,"square_root_precision_denominator":P})
