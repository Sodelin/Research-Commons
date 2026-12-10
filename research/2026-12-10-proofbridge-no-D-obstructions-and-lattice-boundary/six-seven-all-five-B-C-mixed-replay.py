from itertools import product
from collections import Counter
def canon(a,b,c):
 m=[a,b,c,a+b,a+c,a+b+c]
 return tuple(m.index(x) for x in m)
R={}
for a,b,c in product(range(1,9),repeat=3):
 if b!=c:R.setdefault(canon(a,b,c),(a,b,c))
assert len(R)==7
def T(x,y,L):return tuple(int(x==j)+int(y==j)-int(x+y==j) for j in L)
def Z(u):return (sum(x for x in u if x>0),-sum(x for x in u if x<0))
counts=Counter()
for a,b,c in R.values():
 L=sorted(set((a,b,c,a+b,a+c,a+b+c)))
 U,V,X,Y=(T(x,y,L) for x,y in [(a,b),(a,c),(a+b,c),(a+c,b)])
 for u,v in product(range(-18,19),range(-4,4)):
  S=tuple((1-u-v)*i+u*j+v*k for i,j,k in zip(U,V,X))
  if Z(S) not in ((3,2),(4,3)):continue
  options=[]
  for P in (U,V,X,Y):
   B=Z(tuple(x-y for x,y in zip(P,S)))==(2,2)
   C=Z(tuple(x+y for x,y in zip(P,S)))==(3,1)
   options.append("B"*B+"C"*C)
  for flags in product(*options):counts["".join(sorted(flags))]+=1
tested=7*37*8
print("weight equality patterns / lattice cells / candidates supporting all four B-or-C vertices:", len(R), tested, sum(counts.values()))
assert not counts
