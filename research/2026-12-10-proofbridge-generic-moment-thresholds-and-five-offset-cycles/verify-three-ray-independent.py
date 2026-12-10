#!/usr/bin/env python3
"""Finite, independent modular replay of the all-N two-ray witness."""
p=1000003
def rank(M):
    q=[v.copy() for v in M]; r=0
    for j in range(len(q[0])):
        i=next((i for i in range(r,len(q)) if q[i][j]),None)
        if i is None: continue
        q[r],q[i]=q[i],q[r]
        c=pow(q[r][j],-1,p);q[r]=[c*v%p for v in q[r]]
        for i in range(r+1,len(q)):
            c=q[i][j]
            if c:q[i]=[(a-c*b)%p for a,b in zip(q[i],q[r])]
        r+=1
        if r==len(q):break
    return r
def polygon(N):
    if N%2==0:
        m=(N-2)//2;L=m+1;f=lambda j:j*(L-j)
        return [(0,0)]+[(j,-f(j)) for j in range(1,L)]+[(L,0)]+[(j,f(j)) for j in range(L-1,0,-1)]
    m=(N-1)//2;f=lambda j:m*m-j*j
    return [(j,-f(j)) for j in range(m)]+[(m,0)]+[(j,f(j)) for j in range(m-1,-1,-1)]
def row(P,d,U,V):
    # Differentiate signed triangle moment polynomials, scaled by (d+1)(d+2).
    out=[0]*(2*len(P))
    for i,(x,y) in enumerate(P):
        j=(i+1)%len(P);X,Y=P[j]; a=(U*x+V*y)%p;b=(U*X+V*Y)%p
        A=[pow(a,k,p) for k in range(d+1)];B=[pow(b,k,p) for k in range(d+1)]
        dA=sum(k*A[k-1]*B[d-k] for k in range(1,d+1))
        dB=sum((d-k)*A[k]*B[d-k-1] for k in range(d))
        E=(x*Y-y*X)%p;T=sum(A[k]*B[d-k] for k in range(d+1))
        for t,c,m in ((2*i,Y,U),(2*i+1,-X,V)):out[t]=(out[t]+c*T+E*m*dA)%p
        for t,c,m in ((2*j,-y,U),(2*j+1,x,V)):out[t]=(out[t]+c*T+E*m*dB)%p
    return out

normals=[(1,0),(0,1),(1,1)]
for N in range(4,61):
    P=[(i,i*i) for i in range(1,N+1)]
    d=(2*N+2)//3
    T=[row(P,k,U,V) for k in range(d+1) for U,V in normals[:min(k+1,3)]]
    assert rank(T)==2*N and rank(T[:-3])==3*(d-1)
print("PASS independent signed-triangle exact modular ranks N=4..60, prime",p)
