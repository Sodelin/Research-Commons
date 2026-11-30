from math import gcd, isqrt, prod
def prime(p):
    return p>=2 and all(p%d for d in range(2,isqrt(p)+1))
tally=0
for p in [n for n in range(13,420) if prime(n)]:
    t=next(n for n in range(p+1,2*p) if prime(n))
    m=35*p*t; N=m+3
    D=[1]
    for ell in (5,7,p,t):D.extend([ell*h for h in D])
    J={d for d in D if N<=4*d*d and d*d<=4*N}
    assert J=={5*p,7*p,5*t,7*t}
    assert prod(J)==m*m and gcd(m,N)==1
    assert all(m//d in J and gcd(d,m//d)==1 for d in J)
    tally+=1
print(tally,'exact four-divisor, complementary-product and reduced-residue fixtures')
