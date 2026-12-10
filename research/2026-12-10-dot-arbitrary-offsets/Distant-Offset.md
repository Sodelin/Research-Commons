# One offset, two distinct guarantees

Research Commons / ProofBridge, December 10, 2026. Hand mathematics: one-outlier construction from the exploratory pass, sharpened and independently audited; fixed-menu construction from the discrete-offset lane. The included Lean theorem checks two arithmetic lemmas, separation of distinct coefficient layers and the strict partial-mean inequality, not cycle geometry. The examples were separately replayed in Python.

Use the bipartite row/column graph with edge offset c-r and a simple alternating cycle with signed offset counts. See the [original definitions and unrestricted construction](README.md). A nonzero balanced profile has disjoint positive and negative offset multisets a,b, equal size m≥2 and equal sum. Translate the smallest used offset to 0; let M be the largest and S the common sum. Sort both lists increasingly and write prefix sums A_i,B_i (A_0=B_0=0).

## A single reusable outlier for any specified profile

**Theorem.** Define E_i=S−B_(m−i−1)−A_i for 0≤i<m, and E=max E_i. If the allowed menu contains any extra t>E, the profile is realized by a simple cycle with 4m−2 edges using only its support and t. Here M≤E≤S: E_0 and E_(m−1) are respectively b_m and a_m and each E_i≤S. Reflection handles an outlier on the left. No universal choice of one fixed outlier for all profiles follows from this theorem.

A two-edge move (+a,−b) takes row r to row r+a−b through column r+a. Use the successive moves (+a_1,−t), …, (+a_(m−1),−t), (+a_m,−b_1), (+t,−b_2), …, (+t,−b_m). The central move splices the two halves and avoids going backward and forward on the same t edge. Each occurrence in a and b is counted, and t is used m−1 times with either sign. The total row change is zero.

After the splice, row layer i for i=0,…,m−1 has coordinates A_i−it and S−B_(m−i)−it (same row at i=0 only). Column layer i has A_(i+1)−it and S−B_(m−i−1)−it (same column at i=m−1 only). To get these formulas, in the original two halves cumulate the shifts a_j−t, then t−b_j; delete the row at the splice and count the splice column once. Within each proper same-layer comparison, the sum of the smallest k entries of a is strictly less than the sum of the largest k entries of b, for 0<k<m. Each relevant partial mean lies on its own side of the common whole-list mean; equality of both would require both lists to be constant and, by the equal means, identical, contradicting disjointness.

For rows, the largest constant in layer i+1 minus the smallest in layer i is E_i. For columns it is E_(i+1). Thus, when t>E, every coordinate at layer i+1 is below every coordinate at layer i, in each vertex type separately. This excludes every repeat other than loop closure; the column at the splice is used once. Every E_i is actually a collision for this arrangement at t=E_i: use the adjacent rows if i<m−1, or the last pair of adjacent column layers if i=m−1. Hence E is the largest real collision parameter for this sorted arrangement, not a necessary threshold across all constructions. Smaller choices can be classified by the finite collision ratios (D−C)/(j−i) between retained coordinates C−it and D−jt of the same type. Reversing signs and then reorienting the obtained cycle allows the smaller of the two E bounds. For a=(0,0,4,4), b=(1,1,3,3), E=7<S=8. The coarser t>S condition follows and uses one value from any infinite integer menu by choosing an unbounded side.

The proof uses a simple cycle, rather than an arbitrary signed array as in [Hajdu–Tijdeman’s switching-polynomial theorem](https://math.unideb.hu/sites/default/files/inline-files/disctom8.pdf). No novelty priority, minimum-length, finite grid, or cyclic-offset claim.

## A fixed menu for an arbitrarily large profile

**Theorem.** Let D={0,1,2,t}, t an integer ≥3. For m≥1 the ray m(1,−2,1,0) is realizable for every m when t≥4, by a simple cycle of length at most 6m. At t=3 the [four-consecutive-offset classification](../2026-12-10-dot-tomography-observability/Cycle-Length.md) permits m=1 only. In particular the extra offset need not grow with m on this ray.

Use the row sweep notation ab for adding the arc from column r+a to r+b at the current row r (the row subdivides that arc), then advancing one row. A skip advances without edges. Start at r=0. The word is

    2t · [21, t1, skip^(t−3), 0t]^(m−1) · [t1, skip^(t−2), 01].

After entry, the only path has origin at current column r+1 and sink at r+t−1. In a repeat block, 21 prepends a new origin at r+2; t1 at row r+1 moves that origin to r+t+1; 0t at row r+t−1 appends a new sink at r+2t−1. Both offsets from the next current row r+t are precisely 1 and t−1. All newly introduced columns are distinct from the live endpoints and beyond the retired columns because t≥4; all past columns already full or empty. The closing t1 sends the origin to r+t, and the final 01 at r+t−1 joins the existing sink to it. Until closure this is a single path. Entry and exit together contribute one (1,−2,1,0), and each repeat contributes one more. There are 3m rows carrying arcs, hence 6m edges. This is an upper bound, not an optimal length formula.

## Verification

- [Checked Lean source](DistantOffset.lean): distinct layers under 0≤C,D≤S<t and the strict partial-mean comparison after the sorted-list inequalities are supplied; Lean 4.19.0 commit 6caaee842e94, exit 0, SHA-256 44e2ea33e376c88f45e23ca88f3c7459f4bb5c11b367ca68f780c2901effb765. The sharper E calculation and graph constructions are hand proofs.
- [Python replay](replay_outlier.py): 4,209 fixed-menu cases (4≤t≤64, 1≤m≤69), and 5,279 sorted-outlier cases (2≤m≤6, offsets 0,…,7, t=E+1), exit 0. SHA-256 0befd86e719dd540d64040786ae3a5a26cc2d96600ebac8954e504ea2e86d486. Checks row and column simplicity, connectedness, and the exact signed profile; finite replay is not needed for the general proofs.
