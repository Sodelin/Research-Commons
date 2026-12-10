# Exact all-winding lengths on three sparse five-offset rays

For a=3,4,5 let the **whole menu** be S={0,1,a,a+1,a+2}. Prescribe the ordered signed profile
```
p=(a m,−(a+1)m,0,m,0),       m≥1.
```
The exact minimum number of selected rows in one simple alternating bipartite cycle is
```
a=3:     N=6m−2;
a=4:     N=ceil((27m−7)/4);
a=5:     N=ceil((15m−3)/2).
```
Thus winding four has N=22,26,29 respectively, and the formulas cover arbitrarily large winding. They sharpen the earlier paired-crossing bounds on these fixed menus, not on arbitrary larger menus or on other rays. Half the edge length is N.

## Exact certificates for the lower bounds

Use the displayed integer vector q in sorted menu order. A selected row of labels (A,B) has weight q[A]−q[B]−d; an unselected row has weight zero. The exact frontier checks give an integer h with h(start)=0, h(terminal)=H and h(v)≥h(u)+weight on every transition. The data are:
```
a   q                 d  H     states  edges
3   (0,0,4,6,7)       1  2       222     909
4   (0,0,20,27,31)    4  7      1034    4081
5   (0,0,12,15,17)    2  3      5066   19501
```
The affine lower bound is dN≥q·p−H. The dot-products on the ray are 6m,27m,15m respectively, hence the displayed integer minima as lower bounds. The replay independently regenerates the graph and verifies every local inequality with integer arithmetic; it does not use LP or assume optimality of the q vectors.

Sweep integer rows in increasing order. At each row, live columns are the current row through its offset-a+2 column. Keep occupancy of the positive and negative slots, and pair the endpoints of the currently open alternating paths. A selected row chooses two distinct allowed offsets using free sign slots. It creates, extends or joins paths, or closes one path when it is the sole remaining component, which terminates. A skip is allowed. On each nonterminal shift, no singly occupied (unmatched) column may depart, as later rows cannot reach it. These states represent exactly simple finite cycles: no previously closed component is allowed to separate, all chosen rows occur once, and each used column has one edge of each sign. Thus telescoping the certificate applies to every physical cycle, including arbitrary cancellations.

## Exact upper bounds by residue pumps

Words below and in the verifier are in ascending-row order: the digits AB mean positive A and negative B at that row, s skips a row. Each accepted seed at m_0 meets the start state of an indicated directed closed return. The return advances the full signed profile by r copies of (a,−(a+1),0,1,0), with row cost c, according to:
```
a     r    c    seed m_0 and selected-row cost
3     1    6    1 → 4
4     4   27    1 → 5, 2 → 12, 3 → 19, 4 → 26
5     2   15    1 → 6, 2 → 14
```
The seed for a=3 is `41 01 01 01`. At the frontier just after `41`, the return is `01 03 41 s 05 31 s 51 s`.

For the longer exact words at a=4 and a=5, the standalone verifier lists every seed and its insertion index, and the full return word. For a=4, the first three seeds start with 51 and insert immediately after it; the fourth starts with 41, inserts immediately after it and uses the same return rotated by one row. For a=5 both insert after prefix `61 01`. These words are checked as graph edges, not inferred from a sample of final lengths. Each return comes back to the same frontier (slots and path pairings), so it can be inserted any number of times, preserving acceptance. Its profile gain and row cost are exact; the ceilings rise by c under m↦m+r. The residue seeds thus attain the affine lower bound for every m≥1.

The replay verifies (1) the full graph and affine inequalities; (2) all seed and return words, with full five-entry signed histograms and actual insert states; and (3) direct physical matching and connectivity for all m=1,…,96 in each menu, counting rows and checking both column sets and the induced row orbit. The finite literal checks supplement the arbitrary-repetition argument. No whole-sweep Lean claim is made.
