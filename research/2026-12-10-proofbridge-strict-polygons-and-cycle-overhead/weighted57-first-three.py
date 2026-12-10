"""Verify all 5:7 first-three-view collision certificates with integer arithmetic."""
from itertools import permutations, product
from json import load
from pathlib import Path

base=Path(__file__).resolve().parent
data=load(open(base/'weighted57-geometry-data.json'))
CERT=[
 ((0,11),[(2,[(1,2),(3,1),(4,1),(6,2),(8,-1),(9,2),(13,1),(14,1),(17,-1),(18,-1),(20,-2)]),(1,[(7,1)])]),
 ((0,5),[(1,[(0,1)]),(2,[(0,-1),(1,1),(2,-1),(3,1),(4,1),(7,1),(8,1),(9,-1),(10,1),(13,1),(14,-1),(16,1),(17,-1),(18,-1),(19,-1),(20,1)])]),
 ((0,11),[(1,[(2,-1),(4,-1),(5,-1),(8,-1),(9,-1),(11,-1),(14,-1),(15,1),(17,1),(18,1),(19,1)]),(1,[(0,-1),(4,-1),(6,-1),(10,-1),(12,1),(14,-1),(15,1),(18,1),(20,1)])]),
 ((0,5),[(1,[(0,1)]),(1,[(0,-1),(2,-1),(4,-1),(5,-1),(10,-1),(12,-1),(14,-1),(15,1),(16,1),(19,1),(20,1)])]),
 ((0,5),[(1,[(0,1)]),(1,[(0,-1),(2,-1),(4,-1),(5,-1),(10,-1),(12,-1),(14,-1),(15,1),(16,1),(19,1),(20,1)])]),
 ((3,6),[(1,[(0,-1),(3,-1),(4,-1),(7,-1),(9,-1),(11,-1),(14,-1),(15,1),(16,1),(18,1),(20,1)]),(1,[(0,1),(3,1),(4,1),(7,1),(9,1),(11,1),(14,1),(15,-1),(16,-1),(18,-1)])]),
 ((1,7),[(1,[(2,1)]),(1,[(0,1),(5,1),(6,1),(7,1),(9,1),(11,1),(13,1),(14,-1),(18,-1),(19,-1)])]),
]
initial=[[1,3],[2,12],[4,16],[8,32],[16,64]]
def read(V):
  word=iter(map(int,V.split()))
  return [[(next(word),next(word)) for _ in range(next(word))] for _ in range(4)]
def key(V):
  return frozenset(frozenset(map(tuple,B)) for B in V)
def move(V,f,g):
  return [[(sum(1<<f[i] for i in range(5) if a>>i&1),
            sum(1<<g[i] for i in range(7) if b>>i&1)) for a,b in B] for B in V]
def mats(V):
  rows=[]
  for B,(a,b) in zip(V,[(1,0),(0,1),(1,1)]):
    for f,g in B:
      ids=[i for i in range(5) if f>>i&1]+[i+5 for i in range(7) if g>>i&1]
      u,*tail=ids
      for v in tail:
        r=[0]*24
        r[u]=a;r[u+12]=b;r[v]=-a;r[v+12]=-b
        rows.append(r[1:12]+r[13:])
  return rows
assert not (base/'weighted57-positive-1.txt').read_text().strip()
patterns=[read(l) for l in (base/'weighted57-positive-0.txt').read_text().splitlines()]
assert all(V[0]==list(map(tuple,initial)) for V in patterns)
uncovered={key(V) for V in patterns}
assert len(uncovered)==len(patterns)==288 and len(data)==len(CERT)==7
for d,(pair,proofs) in zip(data,CERT):
  V=d['views'];assert V[0]==initial
  orbit=set()
  for q,r,ab in product(permutations((0,1)),permutations((2,3,4)),product((0,1),repeat=2)):
    f=list(q)+list(r)
    g=[2*q[i]+((j+ab[i])%2) for i in (0,1) for j in (0,1)]+[j+2 for j in r]
    orbit.add(key(move(V,f,g)))
  assert orbit<=uncovered and len(orbit)==d['count']
  uncovered-=orbit
  assert len(proofs)==2 and pair[0]<5<=pair[1]
  rows=mats(V)
  for axis,(scale,terms) in enumerate(proofs):
    expected=[0]*22
    assert scale>0
    for label,sign in zip(pair,[1,-1]):
      if label:expected[label-1+11*axis]=sign*scale
    assert [sum(c*rows[i][j] for i,c in terms) for j in range(22)]==expected
assert not uncovered
print('288 positive 5:7 patterns covered by seven first-three-view collisions; 14 exact integer row identities passed')
