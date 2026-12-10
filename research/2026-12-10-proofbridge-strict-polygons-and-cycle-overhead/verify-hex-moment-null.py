#!/usr/bin/env python3
"""Independent rational moment derivative audit for the degree-five hexagon fixture."""
from fractions import Fraction as F
from itertools import combinations
from math import comb

V=[(0,0),(5,0),(9,2),(8,4),(3,4),(-1,2)]
H=[-6,2,-9,-2,-3,-4,6,-2,9,2,3,4]
N=[(0,1),(-1,0),(-1,2),(-2,-1)]
def determinant(o,a,b):
    return (a[0]-o[0])*(b[1]-o[1])-(a[1]-o[1])*(b[0]-o[0])
def rows(d):
    for nx,ny in N:
        T=[nx*x+ny*y for x,y in V]
        for k in range(d+1):
            r=[F(0)]*12
            for i,(x,y) in enumerate(V):
                j=(i+1)%6; X,Y=V[j]
                e0=e1=F(0)
                for l in range(k+1):
                    c=comb(k,l)*T[i]**(k-l)*(T[j]-T[i])**l
                    e0+=F(c,(l+1)*(l+2))
                    e1+=F(c,l+2)
                for t,w in enumerate((Y-y,x-X)):
                    r[2*i+t]+=w*e0
                    r[2*j+t]+=w*e1
            yield r
def rank(R):
    B={}
    for r in R:
        for i in range(len(r)):
            c=r[i]
            if not c: continue
            if i not in B:
                B[i]=[x/c for x in r]
                break
            r=[x-c*y for x,y in zip(r,B[i])]
    return len(B)
assert all(determinant(*triple)>0 for triple in combinations(V,3))
assert all(sum(x*y for x,y in zip(r,H))==0 for r in rows(5))
assert rank(rows(5))==11
assert rank(rows(6))==12 and any(sum(x*y for x,y in zip(r,H))!=0 for r in rows(6))
print("Strict hexagon: the displayed nonzero velocity annihilates all degree 0..5 moments (rank 11); degree 0..6 rank 12.")

