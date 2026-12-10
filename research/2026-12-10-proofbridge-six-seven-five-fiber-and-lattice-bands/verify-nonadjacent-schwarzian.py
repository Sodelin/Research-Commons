import sympy as s
from itertools import combinations
Q=s.Rational
z=s.Symbol('z')
# In adapted coordinates AB=(1,0); physical coordinate change e=(5,3), v=(-3,5).
P=[(0,0),(Q(1,2),-Q(1,100000)),(1,0),(Q(3,4),Q(1,200)),(Q(1,2),Q(1,125)),(Q(1,4),Q(1,200))]
a,b=0,2
E=(5,3);V=(-3,5)
N=[(1,0),(2,1),(0,1),(-1,2)]
ts=sorted({Q(sum(r*x for r,x in zip(n,V)),sum(r*x for r,x in zip(n,E))) for n in N})
assert ts==[Q(-3,5),Q(-1,13),Q(5,3),Q(13)]
def orient(a,b,c):return (b[0]-a[0])*(c[1]-a[1])-(b[1]-a[1])*(c[0]-a[0])
assert all(orient(*R)>0 for R in combinations(P,3))
terms=[]
for k,(x,y) in enumerate(P):
 if k in (a,b):continue
 u=x+z*y
 assert all(0<u.subs(z,t)<1 for t in ts)
 terms.extend([y/u]*(2-int((k-a)%6 in (1,5))))
 terms.extend([y/(1-u)]*(2-int((k-b)%6 in (1,5))))
for t in ts:assert len({x+t*y for x,y in P})==6
g=s.cancel(sum(terms))
B=s.diff(g,z);C=s.diff(g,z,2)/2
F=s.cancel(g**4+3*B**2-4*g*C)
for name,f in [('negative log derivative g',g),('Schwarzian numerator F',F)]:
 n,d=s.fraction(f);n=s.Poly(n,z);d=s.Poly(d,z)
 assert n.count_roots(ts[0],ts[-1])==d.count_roots(ts[0],ts[-1])==0
 assert f.subs(z,ts[0])>0
 print(name,'strictly positive throughout',str([ts[0],ts[-1]]),'via exact root exclusion;',n.degree(),d.degree())
print('physical fixture:',[(E[0]*x+V[0]*y,E[1]*x+V[1]*y) for x,y in P])
