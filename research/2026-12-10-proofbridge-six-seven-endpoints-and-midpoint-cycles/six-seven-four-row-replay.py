#!/usr/bin/env python3
"""Exact finite incidence check for the balanced four-line 6:7 branch."""
from itertools import combinations
from math import gcd

HULL_ROW = (0, 1, 2, 3, 0, 1, 2, 3)
HULL_SIGNS = (1, -1, 1, -1, -1, 1, -1, 1)
SIGNS = HULL_SIGNS + (1, -1, 1, -1, -1)
# For increasing transverse slopes, the two balanced support edges:
EDGE = (((0, 1), (6, 7)), ((1, 2), (5, 6)), ((2, 3), (4, 5)))
UNUSED = [tuple(i for i in range(13) if all(i not in pair for pair in E)) for E in EDGE]


def partition(labels, rows, groups):
    # Every block of a vanishing view has both signs; each x-row contributes at most one point.
    if not labels:
        if 2 <= len(groups) <= 4 and all({SIGNS[i] for i in g} == {-1,1} for g in groups):
            yield tuple(map(tuple,groups))
        return
    i,*remaining=labels
    for g in groups:
        if all(rows[j] != rows[i] for j in g):
            g.append(i)
            yield from partition(remaining,rows,groups)
            g.pop()
    if len(groups) < 4:
        groups.append([i])
        yield from partition(remaining,rows,groups)
        groups.pop()


def mass_row(block):
    return (
        sum(SIGNS[i] for i in block if i<8),            # common hull weight h
        int(8 in block)-int(9 in block),                # 2:2-pair weight b
        int(10 in block)-int(11 in block),              # 2:3 negative weight c
        int(10 in block)-int(12 in block),              # 2:3 negative weight d
    )


def cases():
    configs=marginal=pairs=triples=0
    for p in range(4):
        for q in range(4):
            if p==q:
                continue
            # p is the 2:2 anchor row, q is the 2:3 anchor row.
            rows=HULL_ROW+(p,p,q,q,q)
            options=[]
            for edge,remaining in zip(EDGE,UNUSED):
                cand=[]
                for groups in partition(remaining,rows,[]):
                    pairset=set(edge)
                    pairset.update(pair for g in groups for pair in combinations(g,2))
                    cand.append((groups,pairset,tuple(map(mass_row,groups))))
                options.append(cand)
            for h in range(1,4):
              for b in range(1,7):
                for c in range(1,9):
                  for d in range(c,9):
                    if gcd(gcd(h,b),gcd(c,d))!=1:
                        continue
                    configs+=1
                    good=[]
                    for cand in options:
                        good.append([
                            (G,P) for G,P,R in cand
                            if all(k*h+l*b+m*c+n*d==0 for k,l,m,n in R)
                        ])
                        marginal+=len(good[-1])
                    for G,P in good[0]:
                        for H,Q in good[1]:
                            if P&Q:
                                continue
                            pairs+=1
                            for I,R in good[2]:
                                if (P|Q)&R:
                                    continue
                                triples+=1
    assert (configs,marginal,pairs,triples)==(7344,1528,8,0)
    print("primitive weight/row setups:",configs)
    print("balanced marginal partitions:",marginal)
    print("compatible first-two partitions:",pairs)
    print("compatible three-view triples:",triples)


if __name__ == "__main__":
    cases()
