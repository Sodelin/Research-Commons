#!/usr/bin/env python3
"""Exact bounded checks for the infinite-offset construction and the five-offset pump."""
from collections import Counter
from itertools import combinations

def assess(rows, cols):
    assert len(rows)==len(cols)==len(set(rows))==len(set(cols))
    out=Counter()
    for j,c in enumerate(cols):
        out[c-rows[j]]+=1
        out[c-rows[(j+1)%len(rows)]]-=1
    return {k:v for k,v in out.items() if v}

def affine_route(a,b,allowed):
    m=len(a)
    assert m==len(b) and m>=2 and set(a).isdisjoint(b) and sum(a)==sum(b)
    assert set(a+b)<=set(allowed)
    if m<=3:
        x=0; rows=[]; cols=[]
        for i,j in zip(a,b):
            rows.append(x);cols.append(x+i);x+=i-j
        assert x==0
        return rows,cols
    pairs=list(zip(a,b))
    group=[j for j,(x,y) in enumerate(pairs) if x>y]
    positive=len(group)*2>=m
    if not positive:
        group=[j for j,(x,y) in enumerate(pairs) if x<y]
    end=(min if positive else max)(group,key=lambda j:pairs[j][1])
    leading=sorted((j for j in group if j!=end),key=lambda j:pairs[j][0],reverse=not positive)
    perm=leading+[j for j in range(m) if j not in group]+[end]
    a,b=zip(*(pairs[j] for j in perm))
    s=len(group); free=m-s
    def cv(c):
        return [c]+[0]*free
    ts=[cv(a[j]) for j in range(s-1)]
    for j in range(free):
        f=cv(0);f[j+1]=1;ts.append(f)
    ts.append(cv(b[-1]))
    def add(x,y):
        return [p+q for p,q in zip(x,y)]
    def sub(x,y):
        return [p-q for p,q in zip(x,y)]
    x=cv(0);rows=[];cols=[]
    for p,q in list(zip(map(cv,a),ts))+list(zip(ts,map(cv,b))):
        y=add(x,sub(p,q))
        if p!=q:
            rows.append(x);cols.append(add(x,p))
        x=y
    assert x==cv(0) and len(rows)==2*m-s
    forbidden=[sub(p,q) for S in (rows,cols) for p,q in combinations(S,2)]
    assert all(any(f) for f in forbidden)
    val=[]
    for j in range(free):
        t=next(t for t in allowed if all(any(f[j+2:]) or f[0]+sum(v*c for v,c in zip(val,f[1:]))+t*f[j+1]!=0 for f in forbidden))
        val.append(t)
    def at(f):
        return f[0]+sum(x*y for x,y in zip(val,f[1:]))
    return list(map(at,rows)),list(map(at,cols))

def five(m):
    labels=['24']+['21','41',None,'04']*m+['32','40','03']
    edges={}
    for r,label in enumerate(labels):
        if label is None:
            continue
        a,b=map(int,label)
        assert r+a not in edges
        edges[r+a]=(r+b,r)
    x=min(edges); rows=[]; cols=[]; seen=set()
    while x not in seen:
        seen.add(x);cols.append(x)
        x,r=edges[x];rows.append(r)
    assert x==cols[0] and len(seen)==len(edges)==3*m+4
    result=Counter()
    for r,label in enumerate(labels):
        if label:
            a,b=map(int,label);result[a]+=1;result[b]-=1
    assert {k:v for k,v in result.items() if v}=={0:m,1:-2*m,2:m}

def main():
    n=0
    # Here D is deliberately sparse; every emitted edge is checked.
    for m in range(2,41):
        a=[0]*(m-1)+[3*m-1]
        b=[3]*(m-1)+[2]
        D=sorted(set(a+b)|{7*j*j+19 for j in range(4*m*m+1)})
        rows,cols=affine_route(a,b,D)
        expect=Counter(a);expect.subtract(b)
        assert assess(rows,cols)=={k:v for k,v in expect.items() if v}
        assert len(rows)*2<=3*m
        for j,c in enumerate(cols):
            assert c-rows[j] in D and c-rows[(j+1)%len(rows)] in D
        n+=1
    for m in range(1,129):
        five(m)
    print(f"PASS: {n} sparse-offset profile witnesses, 128 five-offset pump replays")

if __name__=="__main__":
    main()
