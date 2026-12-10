#!/usr/bin/env python3
"""Exact pair-type bound for the sole exceptional ratio in 6:7 three-six-line profiles."""
from collections import Counter
from itertools import combinations, combinations_with_replacement, product

W=(1,2,3)
T=tuple((s,w) for s in ("F","G") for w in W)

def catalog():
    for f,g in product((1,2),(1,2,3)):
        for a in combinations_with_replacement(W,f):
            for b in combinations_with_replacement(W,g):
                if sum(a)!=sum(b):
                    continue
                L=tuple(("F",w) for w in a)+tuple(("G",w) for w in b)
                yield (a,b,Counter(L),Counter(tuple(sorted(p)) for p in combinations(L,2)))

def candidates():
    B=tuple(catalog())
    assert len(B)>0
    out={}
    for unique in W:
        for m_first in (2,3):
            common=dict(zip((w for w in W if w!=unique),(m_first,5-m_first)))
            M=tuple(common.get(w,0) for w in W)
            counts={("F",w):common.get(w,0)+(w==3) for w in W}
            counts.update({("G",w):common.get(w,0)+(w in (1,2)) for w in W})
            used=Counter({(("F",3),("G",1)):3,(("F",3),("G",2)):3,(("G",1),("G",2)):3})
            used.update({(("F",w),("G",w)):3*common.get(w,0) for w in W})
            caps={}
            for L,R in combinations_with_replacement(T,2):
                a,b=counts[L],counts[R]
                bound=a*(a-1)//2 if L==R else a*b
                caps[L,R]=bound-used[L,R]
                assert caps[L,R]>=0
            valid=[]
            def extend(j,sign_counts,cap,profile):
                if len(profile)==5:
                    if all(n==0 for n in sign_counts.values()):valid.append(tuple(profile))
                    return
                for k in range(j,len(B)):
                    f,g,m,p=B[k]
                    if any(v>sign_counts[t] for t,v in m.items()) or any(v>cap[t] for t,v in p.items()):
                        continue
                    nxt=sign_counts.copy()
                    rem=cap.copy()
                    for t,v in m.items():nxt[t]-=v
                    for t,v in p.items():rem[t]-=v
                    extend(k,nxt,rem,profile+[(f,g)])
            extend(0,counts,caps,[])
            out[M]=valid
    expected={m:[] for m in [(0,2,3),(0,3,2),(2,0,3),(2,3,0),(3,0,2),(3,2,0)]}
    expected[(2,0,3)]=[(((3,),(3,)),((3,),(3,)),((3,),(3,)),((3,),(1,1,1)),((1,1),(2,)))]
    assert out==expected
    print("balanced mass-block types:",len(B))
    print("six count profiles / residual fourth-view patterns:",len(out),sum(map(len,out.values())))
    print("remaining count vector and roles:",(2,0,3),out[(2,0,3)])

if __name__ == "__main__": candidates()
