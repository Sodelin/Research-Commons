# Third-extra frontiers and five exact asymmetric sparse rays

## Scope

Write N for the number of selected rows in one simple alternating bipartite cycle (half its edge count). On a normalized integer menu S containing 0,1,b+1 use the signed profile (bm,−(b+1)m,m) on those three offsets and zero elsewhere. Here k=N−(b+1)m is the number of canceled offset pairs, and R=max_{t∈S}|t−1|.

This packet gives (i) complete third-extra classifications for b=2 at radii 3 and 4, including all their sub-menus, and (ii) exact all-length formulas on five specified sparse four-offset menus. The first component uses literal exact enumeration with proved cutoffs. The second uses exact finite frontier potentials and the separately proved all-k adjacent ladder for its upper bound. No general higher-k optimality or unrestricted R≥5 third-extra closure is claimed.

## Complete k=3 radius-three frontier, b=2

In this section 0,1,3 are mandatory and R=3. For m=1 the primitive uses three rows. For m≥2 the earlier sign-floor and one-extra bounds exclude k=0,1. The prior two-extra classification gives m=2 a cycle with N=8 iff −1 is allowed, or both −2 and one of 2,4 are allowed; it excludes k=2 at every m≥3. The new conclusions are:

* **m=2:** if k=2 is excluded, N=9 iff both 2 and 4 are allowed. If not, k≤3 is excluded.
* **m=3:** N=12 iff both −1 and 4 are allowed. Otherwise k≤3 is excluded. The only successful canceled multiset is {−1,−1,4}.
* **m≥4:** no one cycle at k≤3.

At m=2 there are 23 successful canceled multisets without restricting the menu beyond the full enclosing range [−2,4]. Any of those not already forcing an earlier k=2 support contains 2 and 4, and a witness using canceled multiset {0,2,4} is
```
(3,0) (3,1) (0,1) (0,2) (0,4) (0,1) (0,1) (4,1) (2,1).
```
At m=3 a witness using canceled multiset {−1,−1,4} is
```
(0,−1) (3,1) (0,1) (0,4) (0,1) (0,1)
(−1,1) (−1,1) (0,1) (3,1) (3,1) (4,−1).
```
Each list is in cyclic traversal order, starts at row 0, and interprets (a,b') as plus a at current row, minus b' at the next row; advance by a−b'. The companion checks both literal witnesses and the menu-support implication.

## Complete k=3 radius-four frontier, b=2

For every R=4 menu, the all-k ladder gives k=3 at m=4. The prior complete two-extra classification excludes k≤2 there, so N(4)=15. For m≥5 there is no k≤3 realization: this packet checks m=5,6,7 at k=3, and an all-m bound excludes m≥8. Thus the maximum m at k=3, across or within any actual radius-four menu, is 4. This does not exclude higher k at m≥5.

## Why the third-extra enumeration is complete

For R=3,4 the already verified full-menu potentials have row-cost scale d=2(R−2), q(center)=0, q(radius r)=2R−2−r for r>0, and affine inequality q·profile−dN≤2. Their potential bounds apply to arbitrary signed profiles in each full menu, not just the original midpoint test. For our b=2 profile, q·profile=2m(d+1)+md=3dm+2m, so at any k we have m≤(R−2)k+1. At k=3 the cutoffs are 4 and 7, respectively. None of the new proofs assumes the earlier *midpoint minimum* for this unequal target.

For k=3 choose a nondecreasing list of three canceled offset labels in [1−R,1+R] (repetitions allowed). The elementary cut bound Σ |t_i−1|≥m+k−1 skips only impossible lists: shifted column layers give projected total edge length 4m+2Σ |t_i−1| and a connected cycle crosses every interior hull cut at least twice; the hull holds at least N rows. Given such a list, the plus counts are 2m copies of 0 and m copies of 3 plus the list; the minus counts are 3m copies of 1 plus the same list. Rotate to start at the predecessor of any minus occurrence of the smallest canceled label and translate this starting row to 0. Thus the first next-minus label can be fixed to that value even if it happens to be a baseline label. Enumerate every sequence of plus and next-minus incidences with the remaining counts and the row transition equation. Reject repeated rows or plus columns; require closure to row 0 exactly at the final transition. The positive columns then equal the distinct negative columns, so an acceptance is exactly one physical simple alternating cycle. The program gives the complete census:
```
R  m  cancellation lists  DFS visits   successful lists
3  2            66               20525      23
3  3            53              170400       1
3  4            37              326185       0
4  5            87             5015337       0
4  6            63             8222233       0
4  7            40            12428307       0
```
The checker verifies the complete lists at R=3 and the zero outcomes at R=4. The finite depths are fixed by N=3m+3; no heuristic row-span cutoff, visit cap, or inference from an unfinished search appears in the proof. Every sub-menu is handled by retaining only those successful lists whose labels it contains.

## Five all-length sparse exact formulas

Each following menu is exactly the one shown; the necessity is not exported to larger menus. The vector q is in sorted-offset order. Let d be the row-cost scale. The integer frontier potential has initial height 0 and final height h_T. For every accepted cycle q·profile−dN≤h_T.

| b | Sorted menu S | Exact N, all m≥1 | d | q | h_T | States / edges |
|---:|---|---|---:|---|---:|---|
| 2 | {0,1,3,5} | 4m−1 | 2 | (3,0,2,0) | 2 | 174 / 497 |
| 2 | {−3,0,1,3} | 4m−1 | 9 | (7,13,0,10) | 9 | 806 / 2251 |
| 2 | {0,1,3,6} | 3m+ceil((m−1)/2) | 18 | (16,0,31,37) | 9 | 650 / 1793 |
| 2 | {−4,0,1,3} | 3m+ceil((m−1)/2) | 2 | (4,3,0,1) | 1 | 4026 / 11027 |
| 3 | {0,1,4,6} | 5m−1 | 3 | (4,0,3,1) | 3 | 814 / 2267 |

The target dot-products q·profile in these five rows are 8m,36m,63m,7m,15m, respectively; the displayed inequality gives the required lower bounds on integer N. The prior constructive ladder achieves each at all m: its one-extra endpoints F are respectively 2,2,3,3,2, and its witness needs only the mandatory triple and the displayed extreme. No LP optimization is a proof step: suggested q's are verified directly over all exact integer transitions.

For the verification, translate each menu by its smallest offset, so its live columns at row r range from r to r+diameter. Mark each column empty, both sign slots used, or singly used with its sign. Pair those singly used columns that are the endpoints of the same open alternating path. At each selected row, pick two distinct allowed offsets with unused sign slots. They start, extend or join paths, unless they close their own path; closure is permitted only when this is the last open path, and the process ends. A nonterminal step, including a skip, shifts the live window, and its departing column cannot be an unresolved endpoint. This enumerates all finite simple alternating cycles: past used slots are never reused, every processed component is a path until the last closure, and a closed separate component cannot later connect. Assign each selected-row transition weight q(a)−q(b')−d, or zero to a skip. The replay regenerates all reachable states and edges, computes an integer height function and independently checks h(v)≥h(u)+weight on every edge. Telescoping gives the asserted accepted-path inequality for all m. This is exact arithmetic plus a hand geometric interpretation, not a whole-sweep Lean claim.
