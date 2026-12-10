import sympy as s
u,v,U,V=s.symbols("u v U V")
P=[(u,0),(1,0),(1,v),(u,1),(0,1),(0,v)]
def row(d,N):
 A=[0]*12
 for i,p in enumerate(P):
  j=(i+1)%6;q=P[j]
  dx,dy=q[0]-p[0],q[1]-p[1]
  t0,t1=[sum(x*y for x,y in zip(N,w)) for w in (p,q)]
  C=(d+1)*(d+2)
  L=sum(s.Rational(d-k+1,C)*t0**(d-k)*t1**k for k in range(d+1))
  R=sum(s.Rational(k+1,C)*t0**(d-k)*t1**k for k in range(d+1))
  A[2*i]+=dy*L;A[2*i+1]-=dx*L
  A[2*j]+=dy*R;A[2*j+1]-=dx*R
 return [s.expand(x) for x in A]

A,B=s.symbols("A B")
r=v/u; k=(1-v)/(1-u)
h=s.Matrix([A,B,A+B/r,-B,-A-B/r,k*A+(k/r-1)*B,
            -r*A/k,B+r*A,B/k,-B-r*A,-B/k,-r*A+(r/k-1)*B])
xA,yA,xB,yB,xC,yC,xD,yD,xE,yE,xF,yF=h
# Two vanishing support atoms and four affine endpoint values per view.
constraints=[
    xB+xC,xE+xF,yE-yF-r*xF,yD-yA-r*xA,yD+k*xD-yA,yC+k*xC-yB,
    yA+yB,yD+yE,xB-xA-yA/r,xC-xF-yF/r,xC+yC/k-xF,xD+yD/k-xE,
]
assert all(s.cancel(x)==0 for x in constraints)
for N in ((1,0),(0,1)):
    for d in range(6):
        assert s.cancel((s.Matrix([row(d,N)])*h)[0])==0
def dt(d):
    return s.factor((s.Matrix([row(d,(U,V))])*h)[0])
def zero(A):assert s.cancel(A)==0
zero(dt(2)-U*V*(u-v)*(A*v+B)/3)
Q=v*(2*u*u-2*u+1)-(u-1)**2
R=u*(2*v*v-2*v+1)-(v-1)**2
zero(dt(3).subs(B,-A*v)-A*v*(u-1)*U*V*(U*Q-V*R)/20)
def f(x):return (1-x)**2/(2*x*x-2*x+1)
zero(f(f(u))-u+u*(u-1)*(2*u-1)*(u*u-u+1)/(2*u**4-4*u**3+6*u**2-4*u+1))
print("PASS exact grid tangent and mixed d2,d3 off-diagonal")
P0=-u*u*(u*u-10*u+10)/20
P1=-(2*u**4-4*u**3-4*u**2+6*u+1)/20
zero(dt(3).subs(v,u)-U*V*(U-V)*(P0*A+P1*B))
zero(dt(4).subs(v,u).subs({A:P1,B:-P0},simultaneous=True))
positive=2*u*u*(1-u)**2+20*u*(1-u)+5
zero(dt(5).subs(v,u).subs({A:P1,B:-P0},simultaneous=True)
    +U*V*u*u*(u-1)**2*(2*u-1)*(U-V)*(U*U-U*V+V*V)*positive/840)
print("PASS exact degree-five diagonal noncentral tangent and degree-four obstruction")
# Three-ray exception calculation. Q=R=0 would force u=v=1/2 by f-cycle.
F4=dt(4).subs(B,-A*v).subs({U:R,V:Q},simultaneous=True)
T=A*v*(u-1)*(u-v)*(2*u-1)*(2*v-1)*(u+v-1)*(u*v-u+1)*(u*v-v+1)*R*Q
zero(F4-T/15)
# At exceptional nonaxis triples their degree-five row also vanishes.
F5=dt(5).subs(B,-A*v).subs({U:R,V:Q},simultaneous=True)
zero(F5-T*(18*u*u*v*v-4*u*u*v-4*u*v*v+4*u*v+7*u+7*v-7)/42)
for d in range(2,6):
    zero(dt(d).subs({v:u,U:1,V:1}))
print("PASS exact three-view degree-five exceptional directions")
