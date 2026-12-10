#!/usr/bin/env python3
"""Independent finite check: exact modular moment derivatives on strict grid pentagons."""
from itertools import combinations, product
from collections import Counter
from math import comb
P=1000003  # trial-division check below
assert all(P%d for d in range(2,1001))
D=[(1,0),(0,1),(2,1),(-1,2)]
NS=[(-y,x) for x,y in D]
inv=[0]+[pow(k,-1,P) for k in range(1,12)]
def cross(o,a,b):
    return (a[0]-o[0])*(b[1]-o[1])-(a[1]-o[1])*(b[0]-o[0])
def hull(points):
    def walk(it):
        h=[]
        for v in it:
            while len(h)>1 and cross(h[-2],h[-1],v)<=0:
                h.pop()
            h.append(v)
        return h[:-1]
    return walk(points)+walk(reversed(points))
def proj(n,p):
    return n[0]*p[0]+n[1]*p[1]
def exact_rows(h):
    N=len(h)
    for n in NS:
        s=[proj(n,p) for p in h]
        for k in range(2*N-2):
            r=[0]*(2*N)
            for i in range(N):
                j=(i+1)%N
                x,y=h[i]; X,Y=h[j]
                norm=(Y-y,x-X)
                left=right=0
                for l in range(k+1):
                    c=comb(k,l)*s[i]**(k-l)*(s[j]-s[i])**l*inv[l+2]
                    left+=c*inv[l+1]
                    right+=c
                for a in range(2):
                    r[2*i+a]+=left*norm[a]
                    r[2*j+a]+=right*norm[a]
            yield [x%P for x in r]
def rank(rows):
    A={}
    for r in rows:
        for j in range(len(r)):
            if r[j]:
                if j not in A:
                    f=pow(r[j],-1,P)
                    A[j]=[x*f%P for x in r]
                    break
                f=r[j]
                r=[(x-f*y)%P for x,y in zip(r,A[j])]
        if len(A)==len(r): break
    return len(A)
def rounds(h):
    bins=[Counter(proj(n,p) for p in h) for n in NS]
    values=[[proj(n,p) for p in h] for n in NS]
    fixed=set(); rounds=0
    while len(fixed)<5:
        add={i for i in range(5) if sum(
            bins[v][values[v][i]]==1 or
            any(i!=j and values[v][i]==values[v][j] for j in fixed)
            for v in range(4))>=2}-fixed
        assert add, h
        fixed |= add; rounds+=1
    return rounds
C=Counter()
for points in combinations(product(range(4),repeat=2),5):
    h=hull(points)
    if len(h)<5: continue
    C[rounds(h)]+=1
    assert rank(exact_rows(h))==10, h
assert C == {1:392,2:456}, C
print(sum(C.values()),"strict grid pentagons; exact rank 10; peeling by rounds:",sorted(C.items()))

h=[(0,0),(5,0),(13,4),(10,10),(0,10),(-2,4)]
assert len(hull(sorted(h)))==6
assert [sum(sum(proj(n,p)==proj(n,q) for q in h)>1 for n in NS) for p in h]==[3]*6
assert rank(exact_rows(h))==12
print("strict hexagon fixture: all six peeling seeds fail, moment derivative still has full exact rank 12")

