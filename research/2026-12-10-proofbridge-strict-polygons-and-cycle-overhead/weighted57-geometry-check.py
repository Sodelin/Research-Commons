"""Exact geometry check for the 288 surviving positive weighted 5:7 block patterns."""
from collections import Counter
from itertools import permutations,product
from json import load
from pathlib import Path

cwd=Path(__file__).resolve().parent
def views(line):
    a=list(map(int,line.split()));V=[]
    while a:
        k=a[0];V.append(list(zip(a[1:1+2*k:2],a[2:1+2*k:2])));a=a[1+2*k:]
    return V
def morphs():
    for q in permutations([0,1]):
        for r in permutations([2,3,4]):
            for a,b in product(range(2),repeat=2):
                yield list(q)+list(r),[2*q[0]+a,2*q[0]+1-a,2*q[1]+b,2*q[1]+1-b]+[i+2 for i in r]
MORPH=list(morphs())
assert len(MORPH)==48
def mask(m,q):
    return sum(1<<j for i,j in enumerate(q) if m>>i&1)
def canon(V):
    return min(tuple(sorted(tuple(sorted((mask(f,p),mask(g,q))for f,g in B))for B in V[1:]))for p,q in MORPH)
def geom(V,a,b=1):
    A=[]
    for B,N in zip(V,[(1,0),(0,1),(1,1),(b,a)]):
        u,v=N
        for f,g in B:
            ids=[i for i in range(5)if f>>i&1]+[i+5 for i in range(7)if g>>i&1]
            for j in ids[1:]:
                r=[0]*24;r[ids[0]]=u;r[12+ids[0]]=v;r[j]=-u;r[12+j]=-v
                A.append(r[1:12]+r[13:])
    return A
def det(M):
    M=[r[:]for r in M];d=1;s=1
    for i in range(len(M)-1):
        j=next((j for j in range(i,len(M))if M[j][i]),None)
        if j is None:return 0
        if i!=j:M[i],M[j]=M[j],M[i];s=-s
        b=M[i][i]
        for j in range(i+1,len(M)):
            for k in range(i+1,len(M)):
                a,q=divmod(b*M[j][k]-M[j][i]*M[i][k],d)
                assert q==0
                M[j][k]=a
        d=b
    return s*M[-1][-1]
def poly(a,t):
    return sum(x*t**k for k,x in enumerate(a))
assert not (cwd/'weighted57-positive-1.txt').read_text().strip()
C=Counter(canon(views(line))for line in (cwd/'weighted57-positive-0.txt').read_text().splitlines())
assert len(C)==7 and sum(C.values())==288
data=load(open(cwd/'weighted57-geometry-data.json'))
assert len(data)==7
specials=0
for q in data:
    V=q['views'];R=q['rows'];d=q['coefficients'];c=canon(V)
    assert V[0]==[[1,3],[2,12],[4,16],[8,32],[16,64]]
    assert C.pop(c)==q['count']
    assert len(R)==len(set(R))==22
    assert 1<=len(d)<=2
    assert d[-1]!=0
    for t in range(-4,6):
        A=geom(V,t)
        assert det([A[i]for i in R])==poly(d,t)
    if len(d)==2 and d[0] not in (0,-d[1]):
        a,b,J,e=q['exception']
        assert b!=0 and d[0]*b+d[1]*a==0
        A=geom(V,a,b)
        assert len(J)==len(set(J))==22
        assert det([A[j]for j in J])==e and e!=0
        specials+=1
    else:
        assert q['exception']==[]
assert not C and specials==3
print('Exact weighted 5:7 geometry: 288 positive patterns, seven relabeling orbits, seven polynomial minors and all three exceptional minors certified.')
