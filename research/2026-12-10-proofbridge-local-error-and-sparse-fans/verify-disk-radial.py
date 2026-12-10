"""Exact rational bounds for the sharp centered-disk benchmark, r=1."""
from fractions import Fraction as Q
from math import isqrt
import json

S = 2**48

def sqrt_bounds(v):
    if v <= 0:
        return Q(0), Q(0)
    x, d = v.numerator*S*S, v.denominator
    k = isqrt(x//d)
    assert k*k*d <= x < (k+1)*(k+1)*d
    return Q(k,S), Q(k+1,S)

def atan_bounds(inv, count):
    value = sum((Q((-1)**j,(2*j+1)*inv**(2*j+1)) for j in range(count)), Q(0))
    next_value = value+Q((-1)**count,(2*count+1)*inv**(2*count+1))
    return min(value,next_value), max(value,next_value)

l5, u5 = atan_bounds(5,20)
l239, u239 = atan_bounds(239,10)
pi_lo, pi_hi = 16*l5-4*u239, 16*u5-4*l239
assert Q(333,106) < pi_lo <= pi_hi < Q(355,113)
limit_lo, limit_hi = (Q(16,3)*v for v in sqrt_bounds(Q(2,3)))

# Write x=1+d*y. On x<=1-d the profile difference is nonpositive by
# concavity in radius; on x>1+d it is zero. In -1<=y<=1 its positive part
# divided by sqrt(d) is max(0, sqrt((1-y)(2+d(1+y)))-2sqrt((-y)(2+dy))_+).
# The constituent radicals are decreasing, so opposite bin endpoints give
# upper and lower Darboux bounds. Signed total is d^2*pi.
BINS = 4096
points = [Q(2*i,BINS)-1 for i in range(BINS+1)]
records=[]
for k in range(2,9):
    d = Q(1,2**(2*k))
    outer = [sqrt_bounds((1-y)*(2+d*(1+y))) for y in points]
    inner = [sqrt_bounds(-y*(2+d*y)) for y in points]
    lo=hi=Q(0)
    for i in range(BINS):
        lo += max(Q(0), outer[i+1][0]-2*inner[i][1])
        hi += max(Q(0), outer[i][1]-2*inner[i+1][0])
    lo,hi = 4*Q(2,BINS)*lo-Q(1,2**k)*pi_hi,4*Q(2,BINS)*hi-Q(1,2**k)*pi_lo
    assert 0 < lo <= hi and hi-lo < Q(1,100)
    if k==8:
        assert limit_lo-Q(1,32)<lo and hi<limit_hi+Q(1,32)
    # Rounded outward presentation; all validation above uses exact Fractions.
    scale=10**8
    records.append((k, (lo.numerator*scale)//lo.denominator,
                       -((-hi.numerator*scale)//hi.denominator)))
print(json.dumps({"ratio_DecimalScale":10**8,"k_and_epsilon_over_delta_three_halves":records,
                  "bins_per_case":BINS,"radical_precision_scale":S}))
