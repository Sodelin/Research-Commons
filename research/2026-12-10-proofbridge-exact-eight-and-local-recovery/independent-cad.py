from itertools import combinations
from fractions import Fraction
import json
import sympy as s

A=list(map(int,open('t5-dim3-reps.txt').read().split()))
p=A[1:8]
K=[A[22+i*12:34+i*12] for i in range(3)]
kF=[((0,0,0),(0,0,0))]+[(tuple(k[i] for k in K),tuple(k[i+6] for k in K)) for i in range(6)]
kG=[(kF[i][0],kF[p.index(i)][1]) for i in range(7)]
x,y=s.symbols('x y')
det=lambda p,q,r:(q[0]-p[0])*(r[1]-p[1])-(q[1]-p[1])*(r[0]-p[0])
eval_pt=lambda P,x,y:tuple(c+a*x+b*y for c,a,b in P)
C=json.load(open('triangle-cover.json'))
Y=set();U=set()
def factors(f):
 return [s.Poly(g,x,y).monic().as_expr() for g,_ in s.factor_list(f,x,y)[1]]
for ps,qs,cov in [(kF,kG,C[0]),(kG,kF,C[1])]:
 P=[eval_pt(p,x,y) for p in ps];Q=[eval_pt(q,x,y) for q in qs]
 for (a,b,c),j in cov:
  a,b,c,d=P[a],P[b],P[c],Q[j]
  for expr in [det(a,b,c),det(a,b,d),det(b,c,d),det(c,a,d)]:
   for f in factors(expr):
    (Y if f.has(y) else U).add(f)
for p in Y:
 P=s.Poly(p,y)
 U.update(factors(P.LC()))
 U.update(factors(P.discriminant()))
for p,q in combinations(Y,2):U.update(factors(s.resultant(p,q,y)))

def samples(polys):
 for q in (5,10,20,40,80):
  boxes=sorted((Fraction(a),Fraction(b)) for p in polys for (a,b),_ in p.intervals(eps=s.Rational(1,2**q)))
  if all(x[1]<y[0] for x,y in zip(boxes,boxes[1:])):break
 else:raise RuntimeError()
 if not boxes:return [Fraction(0)]
 return [boxes[0][0]-1]+[(x[1]+y[0])/2 for x,y in zip(boxes,boxes[1:])]+[boxes[-1][1]+1]

US=samples([s.Poly(z,x) for z in U])
cnt=0
for u in US:
 pu=s.Rational(u.numerator,u.denominator)
 for v in samples([s.Poly(p.subs(x,pu),y) for p in Y]):
  P=[eval_pt(p,u,v) for p in kF];Q=[eval_pt(q,u,v) for q in kG]
  for a,b,cov in [(P,Q,C[0]),(Q,P,C[1])]:
   def covers(abc,j):
    h,i,k=(a[i] for i in abc);q=b[j]
    t=det(h,i,k)
    return t!=0 and min(t*det(h,i,q),t*det(i,k,q),t*det(k,h,q))>=0
   assert any(covers(ids,j)for ids,j in cov)
  cnt+=1
assert cnt==2204
print({'factors':len(Y)+3,'projection_polys':len(U),'u_intervals':len(US),'sectors':cnt})
