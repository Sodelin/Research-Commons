'''Exact geometry and moment certificate for the normalized hexagon topology survivors.

Run the companion C++ topology enumerator first; optional first argument
is its output path. Uses SymPy for exact univariate inequalities, rational
determinants, and real root isolation. No numerical tolerance is used.
'''
from fractions import Fraction as F
from collections import Counter
import importlib
from pathlib import Path
import sys
import sympy as s
B=importlib.import_module('hex-affine')
L=importlib.import_module('hex-symbolic')
z=L.z
patterns=Path(sys.argv[1]) if len(sys.argv)>1 else B.base/'hex-rank-survivors.txt'
expected={
 (0,(6145,0,16420,656)):((0,4,5,8,9,10,12,13,14,16,17,21),F(2,5),1),
 (0,(6145,656,16420,0)):((0,4,5,8,9,10,12,13,15,16,17,23),F(1,2),1),
 (0,(6145,16420,0,656)):((0,4,5,8,9,10,12,13,14,16,17,22),F(2),1),
 (1,(0,6145,656,16420)):((0,4,5,8,9,10,12,13,14,16,17,20),-F(1,5),-1),
}
def rank(P,d):
 A=[B.d_boundary(P,(-v,u),j) for j in range(d+1) for u,v in B.S]
 return len(B.rref_n(A)[1])
def strict(P):return all(p[0]>0 for p in B.triplepolys(P,None))
def check_line(first,mm,P,H,polys):
 I=L.valid_interval(polys)
 if I==s.false:return None
 key=(first,mm)
 rows,x,sign=expected[key]
 assert I.canonical==(z>0 if sign>0 else z<0).canonical,(key,I)
 Q=[(L.sq(a)+L.sq(b)*z,L.sq(c)+L.sq(d)*z) for (a,c),(b,d) in zip(B.coords(P),B.coords(H))]
 K=s.Matrix([L.s_boundary(Q,(-v,u),j) for j in range(6) for u,v in B.S])
 Pdet=s.Poly(K[list(rows),:].det(method='domain-ge'),z)
 assert not Pdet.is_zero
 real=[]
 for rt in set(Pdet.real_roots()):
  flag=s.simplify(sign*rt>0)
  assert flag in (s.true,s.false),(key,rt,flag)
  if flag==s.true:real.append(rt)
 assert real==[L.sq(x)],(key,real)
 P0=[p+x*h for p,h in zip(P,H)]
 assert strict(P0)
 assert rank(B.coords(P0),5)==11 and rank(B.coords(P0),6)==12
 print('affine family',key,'minor degree',Pdet.degree(),'strict root',x,'ranks (through 5,6)=(11,12)')
 return key
def main():
 count=Counter();source=Counter();seen=set();found=set();point_ranks=Counter()
 for line in patterns.read_text().splitlines():
  f,a,b,c,d,modrank=map(int,line.split());mm=(a,b,c,d)
  assert (f,mm) not in seen
  seen.add((f,mm));source[modrank]+=1
  P,H=B.solve(mm,f)
  if P is None:count['inconsistent after normalization']+=1;continue
  ps=B.triplepolys(P,H)
  if H is None:
   if not strict(P):count['nonstrict point']+=1;continue
   count['strict point']+=1
   r=rank(B.coords(P),5);point_ranks[r]+=1
   assert rank(B.coords(P),6)==12
  else:
   k=check_line(f,mm,P,H,ps)
   if k is None:count['nonstrict line']+=1
   else:count['strict line']+=1;found.add(k)
 assert found==set(expected)
 assert source=={8:32,9:720}
 assert count=={'inconsistent after normalization':48,'nonstrict point':632,'strict point':40,'nonstrict line':28,'strict line':4},count
 print('topology survivors',dict(sorted(source.items())), 'affine geometry',dict(count),'strict point ranks through 5',dict(point_ranks))
 # Explicit missed-peeling fixture and, separately, exact degree-five null tangent.
 P=[(F(x,5),F(y,5)) for x,y in [(0,0),(5,0),(13,4),(10,10),(0,10),(-2,4)]]
 def tie_counts(P):
  ans=[0]*6
  for u,v in B.S:
   n=(-v,u);x=[n[0]*a+n[1]*b for a,b in P]
   for i,t in enumerate(x):ans[i]+=x.count(t)>1
  return ans
 assert min(tie_counts(P))>=3 and rank(P,5)==12
 Q=[(F(x,5),F(y,5)) for x,y in [(0,0),(5,0),(9,2),(8,4),(3,4),(-1,2)]]
 H=[F(v,4) for v in [-6,2,-9,-2,-3,-4,6,-2,9,2,3,4]]
 D=lambda n,j:sum(x*y for x,y in zip(B.d_boundary(Q,n,j),H))
 assert all(D((-v,u),j)==0 for u,v in B.S for j in range(6))
 assert any(D((-v,u),6)!=0 for u,v in B.S)
 print('peeling-failure standalone strict fixture rank 12 through 5; separate strict null tangent through 5 verifies exactly')
if __name__=='__main__':main()
