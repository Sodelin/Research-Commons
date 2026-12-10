#!/usr/bin/env python3
"""Exact quartic invariant and radical for the lower diagonal candidate."""
from sympy import Poly, cancel, expand, factor, rem, resultant, sqrt, symbols
c,l,y=symbols("c l y")
q=2*c*c-c-2
# Positive four-root quartic after deleting -1 at the q diagonal point.
A=14*c+15;B=-106*c-75;C=192*c+116;D=B;E=A
I=rem(expand(12*A*E-3*B*D+C*C),q,c)
J=rem(expand(72*A*C*E+9*B*C*D-27*A*D*D-27*B*B*E-2*C*C*C),q,c)
assert I==4638*c+4789 and J==-416196*c-319030
V=rem(expand(J*J*(l*l-l+1)**3-I**3*(l-2)**2*(l+1)**2*(2*l-1)**2),q,c)
R=Poly(resultant(q,V,c),l).clear_denoms()[1].primitive()[1]
P=252449*l**4-1400132*l**3+2435654*l**2-1400132*l+252449
assert R.rem(Poly(P,l)).is_zero and Poly(P,l).is_irreducible
z=(700066+12544*sqrt(17))/252449
assert expand(252449*z*z-1400132*z+1930756)==0
assert cancel(P/l**2-(252449*((l+1/l)**2-2)-1400132*(l+1/l)+2435654))==0
from sympy import Rational as Q
L=Q(259219,10**5);H=Q(259221,10**5)
assert Poly(P,l).count_roots(L,H)==1 and R.count_roots(L,H)==1
print("PASS alpha0 quartic minimal polynomial and radical reduction")
