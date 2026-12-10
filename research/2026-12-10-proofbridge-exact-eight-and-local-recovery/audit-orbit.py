from itertools import permutations
I=tuple(range(7))
stem=[tuple(tuple(r[1+i*7:8+i*7]) for i in range(3)) for line in open('t5-unresolved-brackets.txt') if (r:=[int(x) for x in line.split()])[0]==3]
assert len(stem)==len(set(stem))==144
s=I,*stem[0]
cyc_rep={(1,2,3,4,5,6,0),(1,2,3,4,0,6,5),(1,2,3,0,5,6,4),(1,2,0,4,3,6,5)}
seen=set();part=[]
for flip in (False,True):
 raw=[[p.index(i) for i in I] if flip else p for p in s]
 for order in ((0,1,2,3),(1,0,3,2),(2,3,0,1),(3,2,1,0)):
  base=raw[order[0]]
  pairs=[[base.index(raw[j][i]) for i in I] for j in order[1:]]
  w=set()
  for new in permutations(I):
   old=[new.index(i) for i in I]
   p=tuple(new[pairs[0][old[i]]] for i in I)
   if p not in cyc_rep:continue
   z=(p,*[tuple(new[q[old[i]]] for i in I) for q in pairs[1:]])
   w.add(z)
  part.append(len(w));seen.update(w)
assert seen==set(stem)
print(len(seen),part)
