#!/usr/bin/env python3
"""Exact arbitrary-cross-ratio replay for 6:7 with two six-line and two five-line views."""
from collections import Counter
from itertools import combinations, permutations, product
from sympy import Matrix, Poly, symbols

T=symbols("t")
FL=(0,1,2)
FH=(3,4,5)
GL=(6,7,8,9,10)
GH=(11,12)

def sub(A,B):
    return tuple(x for x in A if x not in B)

def pairs(A):
    return combinations(A,2)

def mask(G):
    out=0
    for block in G:
        for i,j in pairs(block):
            out |= 1 << (13*max(i,j)+min(i,j))
    return out

def s_views():
    for h,g in product(FH,pairs(GL)):
        for L,H in product(permutations(sub(GL,g)),permutations(GH)):
            yield ((h,)+g,)+tuple(zip(FL,L))+tuple(zip(sub(FH,(h,)),H))

def d_views():
    for h,l,p in product(GH,pairs(FL),FH):
        H0,H1=sub(FH,(p,))
        L,=sub(FL,l)
        for Ga in pairs(GL):
            for Gb in pairs(sub(GL,Ga)):
                G,=sub(sub(GL,Ga),Gb)
                H,=sub(GH,(h,))
                yield (l+(h,), (H0,)+Ga, (H1,)+Gb, (L,G), (p,H))

def systems():
    S0=((3,6,7),(0,8),(1,9),(2,10),(4,11),(5,12))
    R=mask(S0)
    ss=[(m,g) for g in s_views() if not ((m:=mask(g))&R)]
    dd=[(m,g) for g in d_views() if not ((m:=mask(g))&R)]
    found=[]
    prefix=0
    for m,S1 in ss:
        opt=[(n,D) for n,D in dd if not (m&n)]
        prefix+=len(opt)
        for (x,D0),(y,D1) in pairs(opt):
            if not (x&y):
                found.append((S0,S1,D0,D1))
    assert (len(ss),len(dd),prefix,len(found))==(72,156,2184,840)
    print("admissible S / D / S-D / full systems: 72 / 156 / 2184 / 840",flush=True)
    return found

def eq(G,a,b):
    rows=[]
    for block in G:
        for i in block[1:]:
            z=[0]*24
            for j,v in enumerate((a,b)):
                if block[0]: z[2*(block[0]-1)+j]=v
                if i: z[2*(i-1)+j]=-v
            rows.append(z)
    return rows

def no_nonzero_geometry():
    hist=Counter()
    Z=Poly(T,T)
    I=Poly(T-1,T)
    for S0,S1,D0,D1 in systems():
        first=Matrix(eq(S0,1,0)+eq(S1,0,1)+eq(D0,1,1))
        kernel=first.nullspace()
        k=len(kernel)
        assert k in (3,4)
        hist[k]+=1
        B0=Matrix(eq(D1,1,0))
        B1=Matrix(eq(D1,0,1))
        N=(B0+T*B1)*Matrix.hstack(*kernel)
        assert N.shape==(8,k)
        g=Poly(0,T)
        for rows in combinations(range(8),k):
            p=Poly(N[list(rows),:].det(method="domain-ge"),T)
            if p.is_zero:
                continue
            while p.eval(0)==0: p=p.exquo(Z)
            while p.eval(1)==0: p=p.exquo(I)
            g=g.gcd(p)
            if g.degree()==0:
                break
        assert g.degree()==0, g
    assert hist=={3:792,4:48}
    print("first-three-view kernel dimensions:",sorted(hist.items()))
    print("all 840 last-view reduced systems have full column rank for every real t != 0,1")

if __name__=="__main__": no_nonzero_geometry()
