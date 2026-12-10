#!/usr/bin/env python3
"""Exact rank witnesses for three fixed views on strict parabolic-chain polygons."""
from itertools import combinations
from math import isqrt
from hashlib import sha256

PRIME = 1009
MENU = ((1,0),(0,1),(1,1))
assert all(PRIME % f for f in range(2,isqrt(PRIME)+1))

def jacobian_row(vertices, normal, degree):
    """Integer row = (degree+1)(degree+2) times actual derivative."""
    u,v = normal
    n = len(vertices)
    knots = [(u*x+v*y) % PRIME for x,y in vertices]
    row = [0] * (2*n)
    zp = [[pow(knot,h,PRIME) for h in range(degree+1)] for knot in knots]
    for i,(x,y) in enumerate(vertices):
        j = (i+1) % n
        dx,dy = vertices[j][0]-x,vertices[j][1]-y
        # Edge-parameter integrals of z(t)^degree times 1-t and t.
        # In the Bernstein expansion the integrated coefficients before
        # scaling are (degree+1-h) and (h+1), divided by (d+1)(d+2).
        terms = [zp[i][degree-h]*zp[j][h] for h in range(degree+1)]
        a = sum((degree+1-h)*z for h,z in enumerate(terms)) % PRIME
        b = sum((h+1)*z for h,z in enumerate(terms)) % PRIME
        row[2*i] += dy*a
        row[2*i+1] -= dx*a
        row[2*j] += dy*b
        row[2*j+1] -= dx*b
    return [x%PRIME for x in row]

def rank(rows):
    a = [r[:] for r in rows]
    pivots = []
    for j in range(len(a[0])):
        k = len(pivots)
        r = next((i for i in range(k,len(a)) if a[i][j]), None)
        if r is None:
            continue
        a[k],a[r] = a[r],a[k]
        pivots.append(a[k][j])
        inv = pow(a[k][j],-1,PRIME)
        for i in range(k+1,len(a)):
            c = a[i][j]*inv % PRIME
            if c:
                a[i][j:] = [(x-c*y)%PRIME for x,y in zip(a[i][j:],a[k][j:])]
        if len(pivots) == len(a):
            break
    return pivots

def cross(p,q,r):
    return (q[0]-p[0])*(r[1]-p[1])-(q[1]-p[1])*(r[0]-p[0])

for n in range(4,61):
    vertices = [(i,i*i) for i in range(1,n+1)]
    assert all(cross(a,b,c)>0 for a,b,c in combinations(vertices,3))
    for u,v in MENU:
        assert len({u*x+v*y for x,y in vertices}) == n
    if n%2 == 0:
        assert len({(i+j,i*i+j*j) for i,j in zip(range(1,n+1),range(n,0,-1))}) > 1
    d = (2*n+2)//3
    assert all((k+1)*(k+2)%PRIME for k in range(d+1))
    rows = [jacobian_row(vertices,direction,k)
            for k in range(d+1) for direction in MENU[:min(k+1,3)]]
    lower = rank(rows[:-3])
    upper = rank(rows)
    assert len(lower) == 3*(d-1)
    assert len(upper) == 2*n
    if n in (6,7,60):
        print("PASS", n, "d",d,"rank lower/full",len(lower),len(upper),
              "pivot SHA",sha256(",".join(map(str,upper)).encode()).hexdigest())
print("PASS every integer 4 <= N <= 60, prime 1009")
