from itertools import product
from fractions import Fraction as F
V=list(range(5)); choices=[]
for omitted in range(1,5):
 a,b,c,d=[v for v in V if v!=omitted]
 choices.append([((a,b),(c,d)),((a,d),(b,c))])
passing=[]
for word in product(range(2),repeat=4):
 edges=tuple(pair for opts,bit in zip(choices,word) for pair in opts[bit])
 if len(set(edges))==8: passing.append((word,edges))
assert passing==[((0,1,0,1),((0,2),(3,4),(0,4),(1,3),(0,1),(2,4),(0,3),(1,2)))]
# Quadratic arithmetic in Q(phi), phi^2=phi+1.
def m(a,b):return (a[0]*b[0]+a[1]*b[1],a[0]*b[1]+a[1]*b[0]+a[1]*b[1])
phi=(F(0),F(1));invphi=(F(-1),F(1))
assert m(phi,invphi)==(1,0)
gold_cross=m(invphi,invphi)
assert gold_cross==(2,-1) and gold_cross[1]!=0
assert F(1,2)/(-2)==F(-1,4)
print('16 noncrossing pentagon matching assignments, unique regular-affine pattern; exact irrational-vs-rational cross-ratio obstruction')
