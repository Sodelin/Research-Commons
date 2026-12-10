#!/usr/bin/env python3
"""Exact interval certificate for two unrestricted centered-pentagon cap bounds."""
from fractions import Fraction as F
from math import comb

NR, Q, INV = 1000, 100000, 60
SCALE = Q*INV*NR**6

def monomial_bernstein(e, k, i):
    return sum((INV//comb(6,j))*comb(k,j)*comb(e,j)*i**(e-j)*NR**(6-e)
               for j in range(min(k,e)+1))

def folded_lower(nt, i0, i1, h, fixed, cubic):
    """Bound folded integral on t∈[0,1], r∈[i0,i1]/NR, with front cap r c ≤ h."""
    assert all(comb(6,j)*(INV//comb(6,j)) == INV for j in range(7))
    basis = [[(sum(p*monomial_bernstein(e,k,i) for e,p in fixed),
               monomial_bernstein(3,k,i))
              for k in range(7)] for i in range(i0,i1)]

    def mn(b, n):
        return min(p+b*m for row in basis[:n] for p,m in row)

    accum = F(0)
    for j in range(nt):
        tl,tr = F(j,nt),F(j+1,nt)
        ch,cl = (1-tl*tl)/(1+tl*tl),(1-tr*tr)/(1+tr*tr)
        front,back = (-cubic*ch)//1,(cubic*cl)//1
        last = min(i1-1, (h*NR/cl)//1) if cl else i1-1
        assert last >= i0
        v = mn(front, last-i0+1) + mn(back, i1-i0)
        w = 1/(1+(tr if v>=0 else tl)**2)
        accum += w*F(v,SCALE*nt)
    return accum

# P1=(r²)(r²−1)²−.15 r²(r²−1)−.21 c r³.
B1 = folded_lower(2000, 577, 2310, F(163,200),
                  ((6,100000),(4,-215000),(2,115000)), 21000)
# P2=(r²−1)²−.108 r²(r²−1)−.178 c r³.
B2 = folded_lower(3000, 815, 2310, F(33,40),
                  ((0,100000),(4,89200),(2,-189200)), 17800)
assert min(B1,B2)>F(29,1000)
assert F(577,1000)**2 < F(1,3)
assert F(231,100)**2 > F(16,3)
assert F(163,200)**2 > F(83,125)

lo,hi,si=F(77,250),F(30902,100000),F(95105,100000)
assert (4*lo+1)**2<5<(4*hi+1)**2
assert hi**2+si**2<1
gamma0=F(15)*si/(2+hi)*F(7,44)
assert gamma0>F(491,500)
assert F(7,11)*F(29,1000)>max(F(9,500),1-gamma0*F(999,1000))
K_upper=F(509,375)
assert F(4,5)*(7+6*lo+2*lo*lo)/(2+lo)**2 < K_upper
u_bound=K_upper/2+F(1,4000)
assert u_bound<F(33,40)**2
assert u_bound-F(83,125)<F(3,200)
assert 1-u_bound>F(8,25)
C=F(4,3)/F(83,125)*F(3,200)**3/F(8,25)**2
assert F(4,3)/1000**2>C*(F(9,500)+F(1,1000))
print("PASS exact unrestricted pentagon cap bounds and clipped-deficit comparison")
