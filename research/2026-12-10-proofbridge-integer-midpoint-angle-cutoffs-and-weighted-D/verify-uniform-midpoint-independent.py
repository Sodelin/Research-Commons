#!/usr/bin/env python3
"""Independent literal-tuple replay of the fixed midpoint transfer."""
from collections import deque
from functools import lru_cache
# (left east, left west, right east, right west) of forward Q marks
MARK=((0,0,0,0),(1,0,1,0),(0,1,0,1),(0,0,1,1),(1,1,0,0))
@lru_cache(None)
def counts(marks):
    # Two left positions contribute their right stubs and two right positions their left stubs.
    return tuple(sum(MARK[x][(2 if i<2 else 0)+s] for i,x in enumerate(marks))
                 for s in (0,1))
def straight(j):return j in (1,2)
def moves(src):
    marks,u_left,u_curr,z_curr=src
    qm,qn=marks[1:3]
    ae,bw=counts(marks)
    left_plus_east=u_curr-bw
    left_plus_west=u_curr-ae
    for incoming in range(5):
        future=marks[1:]+(incoming,)
        ae2,bw2=counts(future)
        lowest=max(1,ae2,bw2)
        for u_next in (lowest,lowest+1):
            right_plus_east=u_next-bw2
            right_plus_west=u_next-ae2
            opposite=straight(qm) and straight(qn) and qm!=qn and u_left==u_next==1
            if opposite and z_curr==0:continue
            all_blocked=max(left_plus_east,left_plus_west,right_plus_east,right_plus_west)==0
            no_arrive=not(left_plus_east or right_plus_west)
            no_depart=not(left_plus_west or right_plus_east)
            same_straight=straight(qn) and u_curr==u_next==1
            z_need=opposite or all_blocked or same_straight or bool(qn and (no_arrive or no_depart))
            for z_next in range(int(z_need),2):
                yield (future,u_curr,u_next,z_next),u_next-1+z_next-bool(qn)
blank=((0,0,0,0),1,1,0)
graph={}
front=deque([blank])
seen={blank}
while front:
    s=front.popleft()
    graph[s]=tuple(moves(s))
    for t,_ in graph[s]:
        if t not in seen:
            seen.add(t);front.append(t)
assert len(graph)==7113 and sum(map(len,graph.values()))==135607
# Synchronous Bellman-Ford by complete passes, not the frozen verifier's worklist order.
d={x:1000000 for x in graph};d[blank]=0
for rounds in range(1,len(graph)+1):
    nxt=d.copy()
    for u,row in graph.items():
        for v,w in row:
            nxt[v]=min(nxt[v],d[u]+w)
    if nxt==d:break
    d=nxt
else:
    raise AssertionError("potentials did not stabilize")
assert all(d[v]<=d[u]+w for u,row in graph.items() for v,w in row)
assert d[blank]==0 and max(d.values())<1000000
print("PASS independent tuple BFS and synchronous potential:",len(graph),sum(map(len,graph.values())),
      "rounds",rounds,"bounds",(min(d.values()),max(d.values())))
