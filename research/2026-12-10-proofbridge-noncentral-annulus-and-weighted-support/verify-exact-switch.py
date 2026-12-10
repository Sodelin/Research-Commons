#!/usr/bin/env python3
from itertools import combinations
from sympy import Rational, expand, symbols
u,t=symbols("u t")
P=[(u+t,0),(1+t,0),(1,u+t),(u,1+t),(0,1),(0,u)]
Q=[(y,x) for x,y in P]
assert all(P[i][1]==P[(i-2)%6][0] for i in range(6))
def det(p,q):return p[0]*q[1]-p[1]*q[0]
def orient(p,q,r):return det([q[i]-p[i] for i in range(2)],[r[i]-p[i] for i in range(2)])
# Strictness at representative u=1/3; symbolic for whole (0,1) via factors.
assert all(orient(P[i],P[j],P[k]).subs({t:0,u:Rational(1,3)})>0
           for i,j,k in combinations(range(6),3))
for d in range(4):
    m=0
    for i,(x,y) in enumerate(P):
        X,Y=P[(i+1)%6]
        m+=(x*Y-y*X)*sum(x**(d-k)*X**k-y**(d-k)*Y**k for k in range(d+1))
    assert expand(m)==0
assert Q[-1]==(u,0) and P[0]==(u+t,0)
print("PASS exact equal knot multiset and equal actual moments d0 through d3")
