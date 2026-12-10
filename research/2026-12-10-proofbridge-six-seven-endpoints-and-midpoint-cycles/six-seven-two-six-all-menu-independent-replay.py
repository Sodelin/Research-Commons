#!/usr/bin/env python3
"""Exact standard-library proof of the arbitrary-menu two-S 6:7 incidence exclusion."""
from itertools import permutations,combinations
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from math import lcm
FL=(0,1,2); FH=(3,4,5); GL=(6,7,8,9,10); GH=(11,12)
pairs={p:1<<i for i,p in enumerate(combinations(range(13),2))}
def reg():
 for h in FH:
  for l in combinations(GL,2):
   for x in permutations(GH):
    for y in permutations([g for g in GL if g not in l]):
     yield ((h,*l),*zip([f for f in FH if f!=h],x),*zip(FL,y))
def rev():
 for l in combinations(FL,2):
  for th in GH:
   for hf in combinations(FH,2):
    for g0 in GL:
     rem=tuple(g for g in GL if g!=g0)
     for aa in combinations(rem,2):
      bb=tuple(g for g in rem if g not in aa)
      yield ((*l,th),(hf[0],*aa),(hf[1],*bb),
             (next(f for f in FL if f not in l),g0),
             (next(f for f in FH if f not in hf),next(x for x in GH if x!=th)))
def mask(v):
 return sum(pairs[ab] for grp in v for ab in combinations(sorted(grp),2))
v0=next(reg());m0=mask(v0)
v1=[(z,mask(z)) for z in reg() if not mask(z)&m0]
Rv=[(z,mask(z)) for z in rev() if not mask(z)&m0]
assert (len(v1),len(Rv))==(72,156)

systems=set(); compatible=0
for V,M in v1:
    allowed=[(W,N) for W,N in Rv if M&N==0]
    compatible+=len(allowed)
    for i,(W,N) in enumerate(allowed):
        for Z,Q in allowed[i+1:]:
            if N&Q: continue
            systems.add(tuple(tuple(sorted(v)) for v in (v0,V,W,Z)))
assert (compatible,len(systems))==(2184,840)

@lru_cache(None)
def null_basis(views):
    rows=[]
    for (a,b),blocks in zip(((1,0),(0,1),(1,1)),views):
        for g in blocks:
            for j in g[1:]:
                i=g[0]
                r=[0]*26
                r[2*i]=a; r[2*i+1]=b; r[2*j]=-a; r[2*j+1]=-b
                rows.append(list(map(Fraction,r[2:])))
    pivots=[]
    for j in range(24):
        k=len(pivots)
        q=next((i for i in range(k,len(rows)) if rows[i][j]),None)
        if q is None: continue
        rows[q],rows[k]=rows[k],rows[q]
        scale=rows[k][j]
        rows[k]=[x/scale for x in rows[k]]
        for i,r in enumerate(rows):
            if i!=k and r[j]:
                c=r[j]
                rows[i]=[x-c*y for x,y in zip(r,rows[k])]
        pivots.append(j)
    free=tuple(j for j in range(24) if j not in pivots)
    ans=[]
    for f in free:
        v=[0]*24; v[f]=1
        for i,j in enumerate(pivots):v[j]=-rows[i][f]
        den=lcm(*(Fraction(x).denominator for x in v))
        ans.append((0,0)+tuple(int(den*x) for x in v))
    return ans

def trim(p):
    i=len(p)
    while i and not p[i-1]: i-=1
    return tuple(p[:i])

def det_poly(M):
    d=len(M)
    out=[0]*(d+1)
    for p in permutations(range(d)):
        sg=(-1)**sum(p[i]>p[j] for i in range(d) for j in range(i+1,d))
        v=[sg]
        for i,j in enumerate(p):
            a,b=M[i][j]
            w=[0]*(len(v)+1)
            for n,c in enumerate(v):w[n]+=a*c;w[n+1]+=b*c
            v=w
        for j,c in enumerate(v):out[j]+=c
    return trim(out)

def remove_boundary_factors(p):
    while p and not p[0]:p=p[1:] # factor t
    while len(p)>1 and not sum(p): # synthetic division by t-1
        q=list(p[1:])
        for j in range(len(q)-2,-1,-1):q[j]+=q[j+1]
        assert p[0]==-q[0]
        p=tuple(q)
    return p

def remainder(a,b):
    a=list(map(Fraction,a)); b=tuple(map(Fraction,b))
    while len(a)>=len(b):
        f=a[-1]/b[-1]; off=len(a)-len(b)
        for i,y in enumerate(b):a[off+i]-=f*y
        a=list(trim(a))
    return tuple(a)

def gcd_poly(a,b):
    while b:a,b=b,remainder(a,b)
    return tuple(Fraction(x)/a[-1] for x in a)

counts=Counter()
for vs in sorted(systems):
    K=null_basis(vs[:3]); d=len(K); counts[d]+=1
    rows=[tuple((v[2*g[0]]-v[2*j],v[2*g[0]+1]-v[2*j+1]) for v in K)
          for g in vs[3] for j in g[1:]]
    assert len(rows)==8
    common=()
    for ids in combinations(range(len(rows)),d):
        p=remove_boundary_factors(det_poly([rows[i] for i in ids]))
        if not p:continue
        common=gcd_poly(common,p)
        if len(common)==1:break
    assert common==(1,), (vs,common)
assert counts=={3:792,4:48}
print('first S fixed; second S / D / compatible S-D / full systems: 72 / 156 / 2184 / 840')
print('first-three null dimensions:',dict(sorted(counts.items())))
print('all 840 exact maximal-minor gcds are 1 after removing t and t-1')
