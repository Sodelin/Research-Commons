#!/usr/bin/env python3
"""Exact 924-cell equality-type enumeration for the all-C 6:7 split plane."""
from collections import Counter
from itertools import product

# These are all equality types among a,b,c,a+b,a+c,a+b+c when b != c.
REP=((1,1,2),(1,1,3),(1,2,1),(1,2,3),(1,2,4),(1,3,1),(1,3,2))

def split(a,b):
    c=Counter((a,b))
    c[a+b]-=1
    return c

def linear(*terms):
    out=Counter()
    for scale,vec in terms:
        for j,c in vec.items():
            out[j]+=scale*c
    return out

def size(vec):
    return (sum(max(x,0) for x in vec.values()),sum(max(-x,0) for x in vec.values()))

def run():
    tested=0
    survivors=[]
    for a,b,c in REP:
        U,V=split(a,b),split(a,c)
        X,Y=split(a+b,c),split(a+c,b)
        assert all(x==0 for x in linear((1,U),(1,X),(-1,V),(-1,Y)).values())
        for p,q in product(range(-16,17),range(-3,1)):
            tested+=1
            s0=linear((1-p-q,U),(p,V),(q,X))
            if size(s0) not in {(3,2),(4,3)}:
                continue
            if all(size(linear((1,r),(1,s0)))==(3,1) for r in (U,V,X,Y)):
                survivors.append((a,b,c,p,q))
    assert tested==924 and not survivors
    print("weight equality patterns, lattice candidates, survivors:",len(REP),tested,len(survivors))

if __name__ == "__main__": run()
