from fractions import Fraction as F
from itertools import combinations
from collections import Counter
from pathlib import Path
S=((1,0),(0,1),(2,1),(-1,2))
edges=list(combinations(range(6),2))
tri=list(combinations(range(6),3))
base=Path(__file__).parent
def rows(mm):
 out=[]
 for (u,v),m in zip(S,mm):
  for k,(a,b) in enumerate(edges):
   if not (m>>k)&1:continue
   eq=[F(0)]*11
   if a:eq[2*a-2],eq[2*a-1]=-F(v),F(u)
   eq[2*b-2],eq[2*b-1]=F(v),-F(u)
   out.append(eq)
 return out
def rref(A):
 A=[r[:] for r in A];i=0;piv=[]
 for j in range(10):
  k=next((k for k in range(i,len(A)) if A[k][j]),None)
  if k is None:continue
  A[k],A[i]=A[i],A[k];d=A[i][j];A[i]=[v/d for v in A[i]]
  for k in range(len(A)):
   if k!=i and A[k][j]:
    d=A[k][j];A[k]=[a-d*b for a,b in zip(A[k],A[i])]
  piv.append(j);i+=1
 if any(r[-1] and not any(r[:-1]) for r in A):return None,None
 return A,piv
def solve(mm,first):
 A=rows(mm);u,v=S[first]
 eq=[F(0)]*11
 if u:eq[0],eq[10]=F(1),F(u)
 else:eq[1],eq[10]=F(1),F(v)
 A,piv=rref(A+[eq])
 if A is None:return None,None
 free=[k for k in range(10) if k not in piv]
 P=[F(0)]*10
 for i,j in enumerate(piv):P[j]=A[i][-1]
 if not free:return P,None
 assert len(free)==1,(mm,first,free)
 H=[F(0)]*10;H[free[0]]=F(1)
 for i,j in enumerate(piv):H[j]=-A[i][free[0]]
 return P,H
def coords(P):
 return [(F(0),F(0))]+list(zip(P[::2],P[1::2]))
def sub(a,b):return (a[0]-b[0],a[1]-b[1])
def det(a,b):return a[0]*b[1]-a[1]*b[0]
def triplepolys(P,H):
 P,H=coords(P),coords(H if H is not None else [F(0)]*10)
 out=[]
 for i,j,k in tri:
  a,b=sub(P[j],P[i]),sub(P[k],P[i])
  u,v=sub(H[j],H[i]),sub(H[k],H[i])
  out.append((det(a,b),det(a,v)+det(u,b),det(u,v)))
 return out
def val(p,x):return p[0]+x*(p[1]+x*p[2])
def simple_interval(pps):
 lo=hi=None
 for a,b,c in pps:
  if c:continue
  if b==0:
   if a<=0:return None
   continue
  x=-a/b
  if b>0:lo=x if lo is None else max(lo,x)
  else:hi=x if hi is None else min(hi,x)
  if lo is not None and hi is not None and lo>=hi:return None
 return lo,hi
def main():
 stat=Counter();long=[]
 for line in (base/'hex-rank-survivors.txt').read_text().splitlines():
  first,*rest=map(int,line.split());mm=rest[:4]
  P,H=solve(mm,first)
  if P is None:stat['inconsistent normalized']+=1;continue
  ps=triplepolys(P,H)
  if H is None:
   yes=all(z[0]>0 for z in ps)
   stat['convex unique' if yes else 'nonconvex unique']+=1
   if yes:print('OBSTRUCTION',first,mm,coords(P))
  else:
   I=simple_interval(ps)
   if I is None:stat['2D rejected linear']+=1;continue
   stat['2D pending']+=1;long.append((first,mm,P,H,ps,I))
 print(stat)
 for first,mm,P,H,ps,(lo,hi) in long:
  print('FAMILY',first,mm,coords(P),coords(H),lo,hi)
  for x in [F(k,10) for k in range(-200,201)]:
   if all(val(p,x)>0 for p in ps):
    print('convex family witness',x,coords([p+x*h for p,h in zip(P,H)]));break
if __name__=='__main__':main()

def d_boundary(P,n,d):
 from math import comb
 out=[F(0)]*12
 for i,a in enumerate(P):
  j=(i+1)%6;b=P[j];e=sub(b,a);z=n[0]*a[0]+n[1]*a[1];v=n[0]*e[0]+n[1]*e[1]
  A=[comb(d,k)*z**(d-k)*v**k for k in range(d+1)]
  w0=sum(c/F((k+1)*(k+2)) for k,c in enumerate(A))
  w1=sum(c/F(k+2) for k,c in enumerate(A))
  for m,t in enumerate((e[1],-e[0])):out[2*i+m]+=w0*t;out[2*j+m]+=w1*t
 return out
def rref_n(A):
 A=[list(map(F,r)) for r in A];i=0;cols=len(A[0]);piv=[]
 for j in range(cols):
  k=next((k for k in range(i,len(A)) if A[k][j]),None)
  if k is None:continue
  A[k],A[i]=A[i],A[k];d=A[i][j];A[i]=[v/d for v in A[i]]
  for k in range(len(A)):
   if k!=i and A[k][j]:
    d=A[k][j];A[k]=[a-d*b for a,b in zip(A[k],A[i])]
  piv.append(j);i+=1
 return A,piv
def jacobians():
 stat=Counter()
 for line in (base/'hex-rank-survivors.txt').read_text().splitlines():
  first,*rest=map(int,line.split());mm=rest[:4]
  P,H=solve(mm,first)
  if P is None:continue
  ps=triplepolys(P,H)
  if H is None:ws=[P] if all(p[0]>0 for p in ps) else []
  else:ws=[[p+x*h for p,h in zip(P,H)] for x in [F(k,10) for k in range(-50,51)] if all(val(p,x)>0 for p in ps)][:3]
  for z in ws:
   A,piv=rref_n([d_boundary(coords(z),(-v,u),d) for u,v in S for d in range(10)])
   stat[len(piv)]+=1
   if len(piv)<12:
    free=next(j for j in range(12) if j not in piv);h=[F(0)]*12;h[free]=1
    for i,j in enumerate(piv):h[j]=-A[i][free]
    print('JACOBIAN DEFECT',first,mm,coords(z),list(zip(h[::2],h[1::2])),len(piv))
 print(stat)
