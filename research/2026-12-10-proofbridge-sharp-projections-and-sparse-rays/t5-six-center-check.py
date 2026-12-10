"""Exact equal-unit six-center obstruction for normals (1,0),(0,1),(1,1),(1,5)."""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, permutations
from math import gcd, isqrt, lcm

N=6
I=tuple(range(N))
CYCTYPES=((1,2,3,4,5,0),(1,2,3,0,5,4),(1,2,0,4,5,3),(1,0,3,2,5,4))
def apart(p,q): return all(a!=b for a,b in zip(p,q))
DE=[p for p in permutations(I) if apart(p,I)]

def matrix(p1,p2,p3):
    q1=[p1.index(i) for i in I]
    M=[]
    for c,p in [(1,p2),(5,p3)]:
        for i in range(1,N):
            R=[0]*12
            R[i]+=1;R[p[i]]-=1
            R[N+i]+=c;R[N+q1[p[i]]]-=c
            M.append(R[1:N]+R[N+1:])
    return M

def kernel(M):
    A=[r[:] for r in M]
    piv=[]
    for i in range(10):
        k=len(piv)
        j=next((j for j in range(k,10) if A[j][i]),None)
        if j is None:continue
        A[k],A[j]=A[j],A[k]
        for j in range(10):
            if j!=k and A[j][i]:
                a,b=A[k][i],A[j][i]
                r=[a*x-b*y for x,y in zip(A[j],A[k])]
                d=gcd(*r)
                A[j]=[x//d for x in r] if d else r
        piv.append(i)
    K=[]
    for i in range(10):
        if i in piv:continue
        d=lcm(*(A[j][p] for j,p in enumerate(piv)))
        z=[0]*10;z[i]=d
        for j,p in enumerate(piv):z[p]=-A[j][i]*d//A[j][p]
        assert all(sum(x*y for x,y in zip(r,z))==0 for r in M)
        K.append(z)
    return K

def point_coeffs(K,p):
    F=[tuple((0,0) for _ in K)]
    for i in range(1,N):F.append(tuple((z[i-1],z[i+4]) for z in K))
    G=[tuple((u[0],v[1]) for u,v in zip(F[i],F[p.index(i)])) for i in I]
    return F,G

def area(a,b,c):
    return (b[0]-a[0])*(c[1]-a[1])-(b[1]-a[1])*(c[0]-a[0])

def triangle(A,p):
    for a,b,c in combinations(A,3):
        s=area(a,b,c)
        if s and min(s*area(a,b,p),s*area(b,c,p),s*area(c,a,p))>=0:return True
    return False

def hull_contains(A,p):
    if p in A:return True
    for a,b in combinations(A,2):
        if area(a,b,p)==0 and sum((x-y)*(x-z) for x,y,z in zip(p,a,b))<=0:return True
    return triangle(A,p)

def area_poly(u,v,w):
    ((a,b),(e,f)),((c,d),(g,h)),((x,y),(z,k))=u,v,w
    return ((c-a)*(y-b)-(d-b)*(x-a),
      (c-a)*(k-f)+(g-e)*(y-b)-(d-b)*(z-e)-(h-f)*(x-a),
      (g-e)*(k-f)-(h-f)*(z-e))

def zeros(P):
    C,B,A=P
    if not A:
        if B:yield Q(-C,B)
        return
    d=B*B-4*A*C
    if d<0:return
    r=isqrt(d)
    if r*r==d:
        yield Q(-B+r,2*A);yield Q(-B-r,2*A);return
    m=gcd(A,B,C)*(1 if A>0 else -1)
    yield (A//m,B//m,C//m,-1);yield (A//m,B//m,C//m,1)

def isolate(root,bits):
    if isinstance(root,Q):return root,root
    A,B,C,s=root;D=B*B-4*A*C;h=1<<bits;r=isqrt(D*h*h)
    if s==1:return Q(-B*h+r,2*A*h),Q(-B*h+r+1,2*A*h)
    return Q(-B*h-r-1,2*A*h),Q(-B*h-r,2*A*h)

def cell_samples(roots):
    if not roots:
        yield Q(0);return
    for bits in range(4,101,4):
        H=sorted(isolate(r,bits) for r in roots)
        if all(a[1]<b[0] for a,b in zip(H,H[1:])):break
    else:raise RuntimeError('could not isolate distinct roots')
    yield H[0][0]-1
    for a,b in zip(H,H[1:]):yield (a[1]+b[0])/2
    yield H[-1][1]+1

def lift(p,s):
    a,b=p
    return tuple(x*s.denominator+y*s.numerator for x,y in zip(a,b))

def verify_dim2(F,G):
    roots=set(z for tri in combinations(F+G,3) for z in zeros(area_poly(*tri)))
    n=0
    for s in cell_samples(roots):
        A=[lift(p,s) for p in F];B=[lift(p,s) for p in G]
        assert any(triangle(A,q) for q in B)
        n+=1
    return n

def verify_double_hexagon(F,G,P):
    for h in range(4):
        adj=[set() for _ in range(12)]
        for j,p in enumerate(P):
            if j==h:continue
            for i in I:adj[i].add(6+p[i]);adj[6+p[i]].add(i)
        U={0};todo=[0]
        for i in todo:
            for k in sorted(adj[i]-U):todo.append(k);U.add(k)
        if len(U)!=6:continue
        assert len(set(I)&U)==3
        assert all((i in U)!=(6+P[h][i] in U) for i in I)
        D=[tuple((g[0]-f[0],g[1]-f[1]) for f,g in zip(F[i],G[P[h][i]])) for i in I]
        V={D[i] for i in I if i in U}
        W={D[i] for i in I if i not in U}
        if len(V)==1 and W=={tuple((-x,-y) for x,y in vec) for vec in V}:
            return
    raise AssertionError('no double hexagon certificate')

def main():
    counts=Counter();cells=0
    for p1 in CYCTYPES:
        for p2 in DE:
            if not apart(p1,p2):continue
            for p3 in DE:
                if not apart(p1,p3) or not apart(p2,p3):continue
                K=kernel(matrix(p1,p2,p3)); d=len(K)
                if not d:counts['zero kernel']+=1;continue
                F,G=point_coeffs(K,p1)
                if len(set(F+G))<12:
                    assert d==1;counts['forced collision']+=1;continue
                if d==1:
                    assert any(hull_contains([p[0] for p in F],q[0]) for q in G)
                    counts['one-dimensional hull']+=1
                elif d==2:
                    cells+=verify_dim2(F,G);counts['two-dimensional cells']+=1
                elif d==3:
                    verify_double_hexagon(F,G,[I,p1,p2,p3]);counts['double hexagon']+=1
                else:raise AssertionError('unexpected nullity')
    assert counts=={'zero kernel':2780,'forced collision':714,'one-dimensional hull':2128,'two-dimensional cells':390,'double hexagon':22}
    assert cells==20368
    print('Exact six-center t=5 replay:',dict(counts),'; real projective interval certificates:',cells)

if __name__=='__main__':main()
