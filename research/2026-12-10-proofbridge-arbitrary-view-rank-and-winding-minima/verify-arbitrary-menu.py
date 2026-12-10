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

check(3,2,[(0,0),(4,0),(8,3),(2,2)],[equi(1)]*3+[None],3,6)
S=[(F(i),F(4*i*i+pow(3,i,7))) for i in range(1,7)]
T=S[:4]+[affine(S[4],S[3],F(1,100)),affine(S[4],S[5],F(1,200))]+S[5:]
check(7,6,T,[equi(3),[F(0),F(98,100),F(99,100),F(1)],equi(3),
             equi(2),equi(1),equi(1),equi(1)],14,28)
check(7,5,S,[equi(3),equi(2),equi(2),equi(2),equi(1),equi(1)],11,21)
