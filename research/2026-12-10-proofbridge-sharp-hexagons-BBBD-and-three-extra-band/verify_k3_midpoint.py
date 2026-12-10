#!/usr/bin/env python3
"""Independent finite check of the six-block lattice midpoint witness."""
from collections import Counter

def verify(radius, advance):
    R, A = radius, advance
    t = R+1
    blocks = ((t,1,A),(t,1,R-2),(t,1,R-2),
              (2,t,-(R-3)),(0,t,-(R-3)),(0,t,-(A+1)))
    rows, columns, pos, neg, reached = set(), set(), Counter(), Counter(), []
    def edge(x,a,b):
        c=x+a
        assert x not in rows and c not in columns
        rows.add(x); columns.add(c)
        pos[a]+=1; neg[b]+=1
        return c-b
    x=0
    for a,b,L in blocks:
        x=edge(x,a,b); reached.append(x)
        for _ in range(abs(L)):
            x=edge(x,2 if L>0 else 0,1)
            reached.append(x)
    assert x==0 and len(set(reached))==len(reached)==len(rows)
    intervals=((0,A+1),(R,R+A),(R+A+2,2*R+A-1),(2*R+A,3*R+A-2),
               (3*R+A,4*R+A-3),(4*R+A-2,5*R+A-4))
    assert rows=={z for u,v in intervals for z in range(u,v+1)}
    remove={4*R+A-3,2*R+A-1,A+1}
    add={5*R+A-3,3*R+A-1,R+A+1}
    assert remove <= rows and not add & rows
    assert {c-1 for c in columns}==(rows-remove)|add
    m=2*R-3+A
    assert len(rows)==2*m+3
    assert pos-neg=={0:m,2:m} and neg-pos=={1:2*m}

if __name__=='__main__':
    count=0
    for R in range(3,82):
        for A in range(1,R-1):
            verify(R,A)
            count+=1
    print(f"PASS {count} six-block witnesses, radii 3..81 (every A)")
