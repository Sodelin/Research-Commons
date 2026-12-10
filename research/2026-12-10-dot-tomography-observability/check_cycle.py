#!/usr/bin/env python3
"""Independently regenerate the four-offset sweep and check its potential."""
from collections import deque
from itertools import product

potential = dict([["000",0],["120",-3],["102",0],["210",-2],["012",1],["201",-1],["021",-1],["132",5],["321",-1],["312",0],["231",-2]])
top = {0, 3}

def next_edges(state):
    old = [int(q) for q in state] + [0]
    for arc in [None] + [(a,b) for a,b in product(range(4), repeat=2) if a != b]:
        new = old[:]
        if arc is None:
            terminal, cost, label = False, 0, "skip"
        else:
            a,b = arc
            if old[a] & 1 or old[b] & 2:
                continue
            new[a] |= 1
            new[b] |= 2
            terminal = old[a] == 2 and old[b] == 1
            cost = 2 - 3*(int(a in top)-int(b in top))
            label = f"{a}{b}"
        if new[0] not in (0,3):
            continue
        assert sum(b in (1,2) for b in new[1:]) <= 2
        yield label, ("done" if terminal else "".join(map(str,new[1:]))), cost

def main():
    seen, queue, ordinary, terminal = {"000"}, deque(["000"]), 0, 0
    assert potential["000"] == 0
    while queue:
        s = queue.popleft()
        for label, t, c in next_edges(s):
            if t == "done":
                terminal += 1
                assert potential[s] + c >= -3, (s,label)
            else:
                ordinary += 1
                assert potential[t] <= potential[s] + c, (s,label,t)
                if t not in seen:
                    seen.add(t)
                    queue.append(t)
    assert seen == set(potential)
    assert (len(seen),ordinary,terminal) == (11,29,10)
    print("PASS: 11 reachable states, 29 continuing transitions, 10 terminal transitions")

if __name__ == "__main__":
    main()
