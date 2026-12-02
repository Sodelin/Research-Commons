from functools import lru_cache
def t(n):
 return n.bit_count()&1
def solve(B):
 L=1<<(B-1).bit_length(); S=(1<<B)-1
 full={sum(t(i+x)<<x for x in range(B)) for i in range(6*L)}
 masks=sorted({min(x,S^x) for x in full if x not in (0,S)})
 assert all(sum(t(i+x)<<x for x in range(B)) in full for i in range(900))
 @lru_cache(None)
 def dp(s):
  n=s.bit_count()
  if n<=1:return 0
  low=(n-1).bit_length()
  choices={}
  for m in masks:
   l=s&m;r=s^l
   if l and r: choices[min(l,r)]=(l,r)
  best=n-1
  for a,b in sorted(choices.values(),key=lambda ab:abs(ab[0].bit_count()-ab[1].bit_count())):
   if max((a.bit_count()-1).bit_length(),(b.bit_count()-1).bit_length())+1>=best: continue
   best=min(best,1+max(dp(a),dp(b)))
   if best==low:break
  return best
 return B,L,len(full),len(masks),dp(S),(B-1).bit_length(),dp.cache_info().currsize
for k in list(range(2,33))+[40,48,56,64]:
 print(*solve(k),flush=True)
