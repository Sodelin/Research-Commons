import importlib
import sympy as s
B=importlib.import_module('hex-affine')
z=s.Symbol('z',real=True)
def sq(q):return s.Rational(q.numerator,q.denominator)
def valid_interval(ps):
 ins=[sum(sq(a)*z**i for i,a in enumerate(p))>0 for p in ps]
 return s.reduce_inequalities(ins,z)
def s_boundary(P,n,d):
 from math import comb
 out=[0]*12
 for i,a in enumerate(P):
  j=(i+1)%6;b=P[j];e=B.sub(b,a);w=n[0]*a[0]+n[1]*a[1];v=n[0]*e[0]+n[1]*e[1]
  A=[comb(d,k)*w**(d-k)*v**k for k in range(d+1)]
  w0=sum(c/s.Integer((k+1)*(k+2)) for k,c in enumerate(A))
  w1=sum(c/s.Integer(k+2) for k,c in enumerate(A))
  for m,t in enumerate((e[1],-e[0])):out[2*i+m]+=w0*t;out[2*j+m]+=w1*t
 return [s.expand(x) for x in out]

