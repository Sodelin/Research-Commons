from collections import Counter
from fractions import Fraction as F
from math import gcd, lcm
from random import Random
import json

def mu(n):
    z=1
    p=2
    while p*p<=n:
        if n%p==0:
            z=-z
            n//=p
            if n%p==0: return 0
        p+=1
    return -z if n>1 else z

r=Random(20261128)
count=Counter()
for fixture in range(160):
    N=2*r.randrange(15,1100); y=r.randrange(1,N+1)
    alpha=F(r.randrange(3,35),r.randrange(2,6))
    U=F(r.randrange(1,int(N/alpha)+1), r.randrange(1,4))
    V=U+F(r.randrange(1,int(U)+3),r.randrange(1,5))
    q_lo_closed=bool(fixture&1); q_hi_closed=bool(fixture&2)
    def band(q):
        return (q>U or (q_lo_closed and q==U)) and (q<V or (q_hi_closed and q==V))
    exact={}
    for q in range(1,int(V)+1):
        if not band(q) or gcd(q,N)!=1: continue
        for n in range(1,min(N-1,y)+1):
            if not n<N-alpha*q or (N-n)%q!=0 or gcd(n,N)!=1: continue
            k=(N-n)//q
            exact[(k,q)] = -mu(q)*mu(N-n)
    switched={}
    for k in range(1,int(N/U)+1):
        if not k>alpha: continue
        for q in range(1,int(V)+1):
            n=N-k*q
            if band(q) and 1<=n<=y and gcd(n,N)==1:
                switched[(k,q)] = -mu(k)*mu(q)**2*(gcd(k,q)==1)
    assert exact==switched
    D=r.randrange(1,9); truncated={}
    for k,q in exact:
        truncated[k,q]=-mu(k)*sum(mu(d) for d in range(1,D+1) if q%(d*d)==0)*sum(mu(e) for e in range(1,D+1) if gcd(k,q)%e==0)
    ap=Counter()
    for d in range(1,D+1):
        for e in range(1,D+1):
            lam=lcm(d*d,e)
            for k in range(e,int(N/U)+1,e):
                if not k>alpha or gcd(k*d*e,N)!=1: continue
                nlo=max(1,N-k*V); nhi=min(y,N-k*U)
                for n in range(max(1,-(-nlo.numerator//nlo.denominator)),int(nhi)+1):
                    if (N-n)%(k*lam)!=0 or gcd(n,N)!=1: continue
                    q=(N-n)//k
                    if not band(q) or q<=0: continue
                    ap[k,q]-=mu(k)*mu(d)*mu(e)
    assert all(ap[k]==x for k,x in truncated.items()) and not (set(ap)-set(truncated))
    count.update(fixtures=1,divisor_pairs=len(exact),nonzero=sum(x!=0 for x in exact.values()))
    count['zeroed_by_cell_factors']+=sum(x==0 for x in exact.values())
print(json.dumps(count,sort_keys=True))
