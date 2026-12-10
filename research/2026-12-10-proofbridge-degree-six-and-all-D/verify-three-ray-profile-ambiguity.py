#!/usr/bin/env python3
"""Exact signed-fan and projection identities for the central 3-ray pair."""
from itertools import combinations
from sympy import expand, Matrix, Rational, symbols

t,U,V=symbols("t U V")
P=[(2,1-t/2),(1+t/2,2),(-1+t/2,1+t/2)]
P+= [(-x,-y) for x,y in P]
def pair(x,y):
    return x[0]*y[1]-x[1]*y[0]
for i,j,k in combinations(range(6),3):
    q=[P[j][m]-P[i][m] for m in range(2)]
    r=[P[k][m]-P[i][m] for m in range(2)]
    assert pair(q,r).subs(t,0)>0
A=0;M=0
for i in range(3):
    p,q=P[i],P[i+1]
    D=pair(p,q)
    L,R=U*p[0]+V*p[1],U*q[0]+V*q[1]
    A+=D
    M+=D*(L*L+L*R+R*R)
assert expand(A-9-Rational(3,4)*t*t)==0
assert expand(M-5*(12+t*t)**2*(U*U+U*V+V*V)/16)==0
# The full signed projection multiset agrees with a literal permutation.
def projections(u,v):
    return [expand(u*x+v*y) for x,y in P]
for n,perm in [
 ((1,0),(0,5,4,3,2,1)),
 ((0,1),(2,1,0,5,4,3)),
 ((1,-1),(4,3,2,1,0,5)),
]:
    K=projections(*n)
    assert all(expand(K[i].subs(t,-t)-K[j])==0 for i,j in enumerate(perm))
print("PASS strict reference, three projection permutations, even area and quadratic moments")
