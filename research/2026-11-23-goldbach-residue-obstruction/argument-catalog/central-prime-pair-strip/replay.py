from collections import Counter
from itertools import combinations
from math import prod
from random import Random
R=Random(1130); C=Counter()
for N in range(20,502,2):
    for q in (11,13,17,19):
        for ell in (2,3,5,7,11,13,17,19,23):
            if q==ell:continue
            roots={r for r in range(ell) if r*(N-q*r)%ell==0}
            assert roots=={0,N*pow(q,-1,ell)%ell}
            assert len(roots)==(1 if N%ell==0 else 2)
            C['exact_prime_roots']+=1
for _ in range(600):
    N=2*R.randrange(10,1000000); q=29
    ls=R.choice([(2,3),(2,5,7),(3,5,11),(5,7,13),(2,3,5,7)])
    d=prod(ls)
    bad=lambda r:all(r*(N-q*r)%ell==0 for ell in ls)
    roots=[r for r in range(d) if bad(r)]
    assert len(roots)==prod(1 if N%ell==0 else 2 for ell in ls)
    a,B=R.randrange(-230,230),R.randrange(1,400)
    tally=sum(bad(r) for r in range(a,a+B))
    assert abs(d*tally-B*len(roots))<=d*len(roots)
    C['exact_translated_interval_remainders']+=1
for N,q,r in [(210120,313,317),(9602,59,61),(2204,29,31),(6018,61,67)]:
    assert N-q*r==N-r*q
    assert ((N-q*r)>0)==((N-r*q)>0)
    C['symmetric_pair_endpoint_controls']+=1
print(dict(C))
