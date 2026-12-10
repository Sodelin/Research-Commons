"""Exact bivariate-center (nullity two) projective geometry for the seven-center t=5 census."""
from itertools import combinations
from fractions import Fraction as Q
from math import gcd, isqrt
from collections import Counter

I=tuple(range(7))
def parse(line):
    a=list(map(int,line.split()));d=a[0]
    return a[1:8],a[8:15],a[15:22],[a[22+12*i:34+12*i]for i in range(d)]
def pts(K,p):
    F=[tuple((0,0)for _ in K)]
    for i in range(1,7):F.append(tuple((Z[i-1],Z[i+5])for Z in K))
    G=[tuple((u[0],v[1])for u,v in zip(F[i],F[p.index(i)]))for i in I]
    return F,G
def poly(u,v,w):
    ((a,b),(e,f)),((c,d),(g,h)),((x,y),(z,k))=u,v,w
    return ((c-a)*(y-b)-(d-b)*(x-a),
      (c-a)*(k-f)+(g-e)*(y-b)-(d-b)*(z-e)-(h-f)*(x-a),
      (g-e)*(k-f)-(h-f)*(z-e))
def zeros(P):
    C,B,A=P
    if not A:
        if B:yield Q(-C,B)
        return
    d=B*B-4*A*C
    if d<0:return
    r=isqrt(d)
    if r*r==d:
        yield Q(-B+r,2*A);yield Q(-B-r,2*A);return
    m=gcd(A,B,C)*(1 if A>0 else -1)
    yield (A//m,B//m,C//m,-1);yield (A//m,B//m,C//m,1)
def isolate(r,bits):
    if isinstance(r,Q):return r,r
    A,B,C,s=r;D=B*B-4*A*C;h=1<<bits;u=isqrt(D*h*h)
    if s==1:return Q(-B*h+u,2*A*h),Q(-B*h+u+1,2*A*h)
    return Q(-B*h-u-1,2*A*h),Q(-B*h-u,2*A*h)
def samples(R):
    if not R:
        yield Q(0);return
    for bits in range(4,101,4):
        L=sorted(isolate(r,bits)for r in R)
        if all(a[1]<b[0]for a,b in zip(L,L[1:])):break
    else:raise RuntimeError('intervals could not be isolated')
    yield L[0][0]-1
    for a,b in zip(L,L[1:]):yield (a[1]+b[0])/2
    yield L[-1][1]+1
def lift(p,s):
    a,b=p
    return tuple(x*s.denominator+y*s.numerator for x,y in zip(a,b))
def area(a,b,c):
    return (b[0]-a[0])*(c[1]-a[1])-(b[1]-a[1])*(c[0]-a[0])
def verify(A,B):
    for a,b,c in combinations(A,3):
        s=area(a,b,c)
        if s and any(min(s*area(a,b,g),s*area(b,c,g),s*area(c,a,g))>=0 for g in B):return 'hull'
    # Direct coincident labels are excluded separately. Unless this whole chart
    # consists of collinear points, all such coincidences create a triple-area root.
    return None

n=0; tally=Counter(); higher=[]
for num,line in enumerate(open('t5-unresolved-brackets.txt')):
    p1,p2,p3,K=parse(line); d=len(K)
    if d!=2:higher.append(line);continue
    F,G=pts(K,p1);n+=1
    R=set(z for tri in combinations(F+G,3) for z in zeros(poly(*tri)))
    for s in samples(R):
        A=[lift(f,s)for f in F];B=[lift(g,s)for g in G]
        v=verify(A,B)
        if v is None:
            if len(set(A+B))==14:
                print('Possible exception',num,s,p1,p2,p3,K,flush=True)
                v='exception'
            else:
                print('Degenerate sample needs pair roots',num,s,p1,p2,p3,K,flush=True)
                v='collision'
        tally[v]+=1
assert n==4188 and len(higher)==144 and tally=={'hull':464004}
print(n,tally,flush=True)
open('t5-dim3.txt','w').writelines(higher)
