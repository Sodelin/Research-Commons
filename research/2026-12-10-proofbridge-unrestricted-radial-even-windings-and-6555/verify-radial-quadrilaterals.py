import sympy as S
from math import comb, factorial
t,p,q,a,b,c=S.symbols("t p q a b c")
def mom(a,b):
 k=a+b
 return S.Poly(((1+p)**(a+1)+(-1)**a*(1-p)**(a+1))*((1+q)**(b+1)+(-1)**b*(1-q)**(b+1))*S.Rational(factorial(a)*factorial(b),2*factorial(k+2)),p,q).as_expr()
A=[[(mom(i,j)) if i+j<=4 else 0 for j in range(5)] for i in range(5)]

assert A[0][0]==1
def cent(a,b):
    return S.expand(sum(comb(a,i)*comb(b,j)*(-A[1][0])**(a-i)*(-A[0][1])**(b-j)*A[i][j]
                        for i in range(a+1) for j in range(b+1)))
mu=S.Matrix([cent(2,0),cent(1,1),cent(0,2)])
w=[(2,0),(1,1),(0,2)]
M=(S.Matrix([[cent(i+k,j+l) for k,l in w] for i,j in w])-S.Rational(7,5)*mu*mu.T)
P,Q=p*p,q*q
assert S.expand(M[0,0]-(P+3)**2/324)==0
assert S.expand(M[:2,:2].det()+(P+3)**2*(5*P*Q-5*P-5*Q-3)/87480)==0
F=(P*Q-P-Q-15)*(5*P**2*(Q**2+Q-2)+5*Q**2*(P-2)+P*Q-6*P-6*Q)
assert S.expand(M.det()-F/9841500)==0
assert M.subs({p:0,q:0}).nullspace()==[S.Matrix([1,0,1])]
print("PASS exact quadrilateral moment PSD certificate")
