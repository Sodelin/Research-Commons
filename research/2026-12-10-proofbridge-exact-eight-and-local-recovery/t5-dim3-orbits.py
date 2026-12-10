from itertools import permutations
from collections import Counter
I=tuple(range(7))
def parse(line):
 a=list(map(int,line.split()));d=a[0]
 return tuple(a[1:8]),tuple(a[8:15]),tuple(a[15:22]),[a[22+12*i:34+12*i]for i in range(d)]
def cycles(p):
 R=set(I);C=[]
 while R:
  a=min(R);q=[a];R.remove(a);b=p[a]
  while b!=a:q.append(b);R.remove(b);b=p[b]
  C.append(q)
 return sorted(C,key=lambda q:(-len(q),q))
def inv(p):return tuple(p.index(i)for i in I)
def comp(p,q):return tuple(p[q[i]]for i in I)
def conj(p,c):return comp(comp(c,p),inv(c))
KLEIN=[(0,1,2,3),(1,0,3,2),(2,3,0,1),(3,2,1,0)]
CYC=[(1,2,3,4,5,6,0),(1,2,3,4,0,6,5),(1,2,3,0,5,6,4),(1,2,0,4,3,6,5)]
CENT={p:[q for q in permutations(I)if comp(p,q)==comp(q,p)]for p in CYC}
def norm(P):
 B=cycles(P[1]);flat=[x for q in B for x in q];c=tuple(flat.index(i)for i in I);Q=[conj(p,c)for p in P]
 return min(tuple(conj(p,v)for p in Q) for v in CENT[Q[1]])
def canon(P):
 options=[]
 for Q in (P,tuple(inv(p)for p in P)):
  for o in KLEIN:
   q=inv(Q[o[0]])
   options.append(norm([comp(q,Q[i])for i in o]))
 return min(options)
D={};counts=Counter()
for line in open('t5-dim3.txt'):
 p1,p2,p3,N=parse(line)
 if len(N)!=3:continue
 j=canon((I,p1,p2,p3));D[j]=line;counts[j]+=1
print('orbits',len(D),'sizes',list(counts.values()))
for p,c in counts.items():print(p,c)
assert len(counts)==1 and list(counts.values())==[144]
open('t5-dim3-reps.txt','w').writelines(D.values())
