#!/usr/bin/env python3
"""Exact finite arithmetic checks of the side-tile rank witness, not its universal proof."""
from fractions import Fraction as F
from itertools import combinations
from math import comb,isqrt

P=1000003
assert all(P%j for j in range(2,isqrt(P)+1))

def mod(x):
    x=F(x)
    return x.numerator*pow(x.denominator,-1,P)%P

def ccw(p,q,r):
    return (q[0]-p[0])*(r[1]-p[1])-(q[1]-p[1])*(r[0]-p[0])

def line(p,q):
    assert p[0]!=q[0]
    s=(q[1]-p[1])/(q[0]-p[0])
    return s,p[1]-s*p[0]

def intersect(l,r):
    assert l[0]!=r[0]
    return (r[1]-l[1])/(l[0]-r[0])

def affine(p,q,t):
    return tuple((1-t)*a+t*b for a,b in zip(p,q))

def cells(scaffold,divisions):
    V=[tuple(map(F,v)) for v in scaffold]
    assert all(ccw(a,b,c)>0 for a,b,c in combinations(V,3))
    W=[]
    lines=[line(V[i],V[(i+1)%len(V)]) for i in range(len(V))]
    assert len({s for s,t in lines})==len(lines)
    assert all(intersect(a,b)!=intersect(a,c) for a,b,c in combinations(lines,3))
    for i,fracs in enumerate(divisions):
        a,b=sorted([V[i][0],V[(i+1)%len(V)][0]])
        if fracs is None:
            continue
        coords=[a+(b-a)*f for f in fracs]
        assert coords[0]==a and coords[-1]==b
        W.extend((u,v,lines[i]) for u,v in zip(coords,coords[1:]))
    return W

def equi(n):
    return [F(i,n) for i in range(n+1)]

def row(W,a,b):
    out=[]
    for u,v,(s,t) in W:
        for h in (0,1):
            total=F(0)
            for j in range(b+1):
                k=a+j+h+1
                total+=comb(b,j)*s**j*t**(b-j)*(v**k-u**k)/k
            out.append(mod(total))
    return out

def rank(A):
    A=[r[:] for r in A]
    piv=[]
    for j in range(len(A[0])):
        k=len(piv)
        i=next((i for i in range(k,len(A)) if A[i][j]),None)
        if i is None:
            continue
        A[i],A[k]=A[k],A[i]
        piv.append(A[k][j])
        inv=pow(piv[-1],-1,P)
        for i in range(k+1,len(A)):
            f=A[i][j]*inv % P
            if f:
                A[i][j:]=[(a-f*b)%P for a,b in zip(A[i][j:],A[k][j:])]
    return piv

def check(m,d,scaffold,divisions,n,expected):
    W=cells(scaffold,divisions)
    assert len(W)==n
    A=[row(W,k-j,j) for k in range(d+1) for j in range(min(k+1,m))]
    piv=rank(A)
    assert len(piv)==expected
    print("PASS",m,d,n,"shape",len(A),len(A[0]),"rank",len(piv),"pivots",piv)


def volume(V,a,b):
    total=F(0)
    for i,p in enumerate(V):
        q=V[(i+1)%len(V)]
        s,t=line(p,q)
        for j in range(b+2):
            k=a+j+1
            total-=F(comb(b+1,j),b+1)*s**j*t**(b+1-j)*(q[0]**k-p[0]**k)/k
    return mod(total)

eps=F(1,100)
V=[(-eps,3-3*eps),(F(-1),F(0)),(F(0),F(-1)),(F(1),F(0)),
   (eps,3-3*eps),(F(0),3-eps)]
W=cells(V,[equi(3),[F(0),F(98,100),F(99,100),F(1)],equi(3),
           equi(2),equi(1),equi(1)])
assert len(W)==13
A=[row(W,k-j,j)+[volume(V,k-j,j)]
   for k in range(7) for j in range(min(k+1,6))]
pivs=rank(A)
assert len(A)==len(A[0])==len(pivs)==27
print("PASS m6 d6 N13 normalized exceptional parity, augmented rank",len(pivs))
