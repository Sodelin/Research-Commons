"""Recompute period lower bounds using the immutable published diameter-six fan."""
from fractions import Fraction as F
from pathlib import Path
from hashlib import sha256
from functools import reduce
from math import gcd,lcm
import json,sys

assert len(sys.argv)==2, "usage: python3 verify-period-floors.py diameter6-certificate.json"
raw=Path(sys.argv[1]).read_bytes()
assert sha256(raw).hexdigest()=="e2a9a188729b1d1bbbdf5d330039ff47dff6a0e1b0285c550deee69f5d1cf6bb"
menus=json.loads(raw)["diameter6"]
assert len(menus)==6 and sum(len(row["V"]) for row in menus)==274
floor=[]
for row in menus:
    denominators=[q["den"]//reduce(gcd,[q["den"],*q["q"]]) for q in row["V"]]
    floor.append(lcm(*denominators))
assert floor==[60,12,9240,2,12,6]
assert lcm(*floor)==9240
menu=menus[2]
assert menu["S"]==[0,1,2,5,6] and menu["coord"]==[2,5,6] and len(menu["V"])==64
seen=[]
for z,slope in [((-1,-8,7),F(54,5)),((0,-1,0),F(43,6)),((-1,-3,2),F(54,7)),
                ((0,-6,5),F(63,8)),((-3,2,-1),F(51,11))]:
    assert reduce(gcd,z)==1
    a,b,c=z
    prof=[a+4*b+5*c,-2*a-5*b-6*c,a,b,c]
    assert sum(prof)==0 and sum(j*p for j,p in zip(menu["S"],prof))==0
    h=max(F(sum(a*b for a,b in zip(v["q"],z)),v["den"]) for v in menu["V"])
    assert h==slope
    seen.append(h.denominator)
assert lcm(*seen)==9240

U=(-3,0,-1); A=(-2,0,-1); C=(-1,-2,1); E=(-1,0,-1)
def ax(a,c,e):
    assert min(a,c,e)>=0
    return tuple(u+a*x+c*y+e*z for u,x,y,z in zip(U,A,C,E))
def L(z): return -2*z[0]-z[1]
def N(z):return L(z)-2+(z[0]-z[1]-2*z[2]!=-1) # published exact translated-cone rule
checks=delays=0
for t in range(1,65):
    for m in (0,t-1,t,t+1,2*t):
        z=ax(0,m,t)
        assert N(z)-L(z)==(-2 if m==t else -1)
        for j in range(1,17):
            zz=ax(2*(j-1),j*m,j*(t-1)+1)
            assert zz==tuple(j*x for x in z)
            assert N(zz)-j*L(z) in (-2,-1)
            checks+=1
    for period in range(1,33):
        assert N(ax(0,t,t))-L(ax(0,t,t))!=N(ax(0,t+period,t))-L(ax(0,t+period,t))
        delays+=1
print({"vertex_denominator_lower_divisors":floor,"witness_denominators":seen,
       "affine_multiplier_checks":checks,"affine_delay_checks":delays})
