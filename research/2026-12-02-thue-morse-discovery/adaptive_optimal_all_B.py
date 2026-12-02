from hashlib import sha256
def t(n):return n.bit_count()&1
def identify(B, oracle):
 if B<1: raise ValueError('nonempty range required')
 m=(B-1).bit_length()
 if not m:return 0
 initial=oracle(0); q=0; P=1<<m
 while P>2:
  q_even=q+(q&1)
  z=oracle((q_even-q)*P+P//2) ^ initial ^ t(q)
  h=int(z!=(t(q_even)^1))
  q=2*q+h;P//=2
 a=2*q+(initial^t(q))
 assert a<B
 return a
tested=0; worst=0
for B in list(range(1,129))+[255,256,257,511,512,513,1023,1024,1025,4096,6001,16384]:
 for a in range(B):
  trace=[]
  def sample(i):
   trace.append(i);return t(a+i)
  assert identify(B,sample)==a,(B,a,trace)
  assert len(trace)==(B-1).bit_length(),(B,a,trace)
  tested+=1;worst=max(worst,len(trace))
print('passed real exact parity algorithm',tested,'positive cases; max depth',worst)
