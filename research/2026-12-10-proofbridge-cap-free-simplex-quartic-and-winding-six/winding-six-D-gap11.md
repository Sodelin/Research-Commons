# Winding-six extra-D exact base at a=11

For the adjacent five-offset ray at a=11, there is no winding-six simple connected cycle with excess seven, c_a=c_T=3, c_D=1 and c_0=c_1=0. The prior hand proof [winding six ordinary pair pruning](winding-six-ordinary-pair-pruning.md) reduces this histogram to C=5, unmatched −a,+T and no up. By the separate [gap insertion theorem](https://github.com/Sodelin/Research-Commons/blob/959b0be914fa87fb9aa07f9e52e23cc95c63cc48/research/2026-12-10-proofbridge-sharp-summaries-gap-stabilization-and-6555-closure/gap-insertion.md), a=10 would imply a=11 for this histogram, so the same exclusion holds at a=10. This does not exclude extra-a or extra-T histograms or extra D at a≥12.

The source uses the same exact row-frontier and moment-register construction described in the companion [winding six zero one bases](winding-six-zero-one-bases.md), with no one-up port obligations needed. The first selected row has positive offset a,D,or T, since positive 0 at the minimum row would require a negative 0 at that row or a smaller row to fill that column; the histogram has no negative 0. With first positive D the negative offset is 1,a,or T, since negative D would repeat that edge and negative 0 is absent. This gives a disjoint exhaustive first-row partition of five exact cases, listed as (positive,negative) with * meaning any permitted negative:

    (a,*):         1 visit,           1 memo key;
    (D,1): 26,085,811 visits, 18,063,902 memo keys;
    (D,a):     44,681 visits,     33,095 memo keys;
    (D,T):  1,886,990 visits,  1,396,578 memo keys;
    (T,*): 12,413,250 visits,  8,944,467 memo keys.

The exact compact key omits the farthest nonfresh column at relative index W−2. Only row r−1 can have reached it, using the maximal offset T; therefore its slot is zero if the previous-T sign is zero, and otherwise it is a single open endpoint of that sign. Its unique opposite endpoint lies among the retained columns, contains the omitted column's index, and determines the omitted endpoint's partner. The last slot W−1 is always fresh. Thus the stored 12 columns, sign of previous T, and remaining registers determine the full key without ambiguity at gap 11. The code also checks this recovery invariant for every visited memo key. With five bits per retained slot the frontier needs two 32-bit words. Exact comparisons after hashing protect against collision.

Run `node --expose-gc --max-old-space-size=350 winding-six-D-gap11.js`. The source's SHA-256 is 2e3fc31f6e17d4303c7dd62ca6082b084a67d89b929e4dfca22389f153008f62. The frozen five-row assertion replay exited 0 after 29.726 seconds on Node v24.22.3, with all rows impossible and no cap reached. Peak table allocation is 402,653,184 bytes, reused sequentially. This is an exact finite result, not a full Lean formalization.
