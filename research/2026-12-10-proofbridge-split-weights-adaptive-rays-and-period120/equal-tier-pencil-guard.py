#!/usr/bin/env python3
"""Exact signed-first-moment check for the two-weight 2-heavy-per-sign case."""
from itertools import combinations, product
from sympy import Matrix, factor, symbols

u, v = symbols("u v")
Z = Matrix([0, 0])
A = [Z, Matrix([1, 0])]
B = [Matrix([0, 1]), Matrix([u, v])]
D = {(i, j): B[j]-A[i] for i,j in product(range(2),repeat=2)}

def det(a,b):
    return a[0]*b[1]-a[1]*b[0]

factors = [factor(det(d,e)) for d,e in combinations(D.values(),2)]
assert factors == [-u, 1, 1-u, u+v, v, 1-u-v]
print("distinct heavy-edge direction guards:", factors)

def meet(a,b,d,e):
    # a + r*d = b + s*e  =>  r = det(b-a,e)/det(d,e)
    p = (a+d*det(b-a,e)/det(d,e)).applyfunc(factor)
    assert factor(det(p-a,d)) == 0 and factor(det(p-b,e)) == 0
    return p

# A0 splits along (d10,d11), A1 along (d00,d01).
negative_lights = [meet(A[0],A[1],D[1,j],D[0,k])
                   for j,k in product(range(2),repeat=2)]
# B0 splits along (d01,d11), B1 along (d00,d10).
positive_lights = [meet(B[0],B[1],D[i,1],D[l,0])
                   for i,l in product(range(2),repeat=2)]
assert negative_lights == [
    Matrix([1,-1]),Matrix([v/(u+v),-v/(u+v)]),
    Matrix([1,v/(u-1)]),Matrix([1-u,-v]),
]
assert positive_lights == [
    Matrix([u,v+1]),Matrix([u*(u+v-1)/(u+v),(u*v+u+v*v)/(u+v)]),
    Matrix([u,(u*v+u-1)/(u-1)]),Matrix([u-1,v+1]),
]
M = (2*(sum(A,Z)-sum(B,Z))+sum(positive_lights,Z)-sum(negative_lights,Z)).applyfunc(factor)
assert (M-Matrix([3*(u-1),3*(v+1)])).applyfunc(factor) == Z
# M=0 would force u=1; this makes d00 and d11 parallel.
assert det(D[0,0],D[1,1]).subs(u,1) == 0
print("signed planar first moment:", tuple(M))
print("zero signed first moment contradicts distinct heavy-edge directions")

# In view d00, A1 and B1 already split along the pencil lines with second
# indices equal to 0. The residual two lights on each side have indices 1,3.
N = [negative_lights[k] for k in (1,3)]
P = [positive_lights[k] for k in (1,3)]
straight = [factor(n[0]-p[0]) for n,p in zip(N,P)]
crossed = [factor(n[0]-p[0]) for n,p in zip(N,P[::-1])]
f = u*u+u*v-u-2*v
g = 2*u*u+2*u*v-2*u-v
assert all(factor(e-w)==0 for e,w in zip(straight,(1-u,-2*(u-1))))
assert all(factor(e-w)==0 for e,w in zip(crossed,(-f/(u+v),-g/(u+v))))
assert (g-2*f).expand()==3*v
print("both residual light-pair matchings in d00 violate the direction guards")
