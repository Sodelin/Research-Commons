# Batch the growing-spacing offset family without visiting its offsets

Dec. 9, 2026. Follow-on to the [truncated band algorithm](../2026-12-09-downstream-workload-and-truncated-offsets/README.md) and [sharpness witness](../2026-12-09-seed-weighted-contraction-and-sharpness/README.md). The answer is a **sum across offsets**, not the list of their individual mismatch counts. No primality or asymptotic residue claim.

## The new operation

For fixed terminal words and the (4,−2) substitution, take a truncated progression of shifts with spacing D=2^d (or a fixed multiple of it). We want the total number of unequal physical position pairs whose difference belongs to that progression. Subtract two prefix-at-cutoff answers as before. The previous implementation answered a wholly accepted rectangle by constructing length-D residue histograms. Replace that step with an exact memoized **congruence-only rectangle** query.

Write G_j(U,V,R) for unequal pairs across full blocks of remaining depth j with local index difference congruent to R mod D. If the possible difference interval [1−L_V,L_U−1] contains no representative of R, return zero. Otherwise break into the two child partitions, update R to R−x+y at child starts x,y, and sum. At terminal level compare slots directly. A partial rectangle with an active cutoff continues to use the previous spectral/lattice recursion, invoking G on its wholly accepted children. Both kinds of query preserve the same absolute congruence. The returned integer can be of order N²; use exact integer counters.

## Why there is no length-D table

At remaining depth j, every block start in the traversal is a multiple of the grid g_j=2^(j+1), including the origins of blocks nested inside previously accepted rectangles. Therefore every G residue is in the same translated class modulo gcd(D,g_j). For j≥d−1 there is only one possible residue modulo D per block-type pair. For j<d−1, the number of viable residues is bounded in two distinct ways: at most D/g_j=2^(d−j−1), and at most O(4^j/g_j+1)=O(2^j), because a residue must have a representative in a physical difference interval of length O(4^j). The two bounds run in opposite directions. Summing their minimum over levels uses O(k+√D) states (for a fixed multiple of 2^d this remains true up to fixed factors). Only a constant number of children per state are considered. Combining with the old active-cutoff bound gives soft-O(N^(1/4)+√D) time and space for the aggregate, with fixed grammar and terminal label alphabet, and full block lengths comparable to N.

The same reasoning applies to p>c≥2 with g=gcd(p,c)>1, block lengths Θ(p^j) and grid g^j. For D a fixed multiple of g^a the full rectangle state count sums O(min(g^(a−j),(p/g)^j)) up to constants over j<a, plus O(k) high levels. This is soft-O(D^(log(p/g)/log p)) in addition to the old active-cutoff bound. It is not a guarantee for arbitrary large coprime spacings.

## Test the actual sharpness offsets

In the (4,−2) witness at remaining depth j and descent h≈j, the shifts form a truncated progression of spacing 2^(j+2) and size 2^(h−1). In the two isolated bottom words being compared N is Θ(4^j), so √D=Θ(N^(1/4)). Thus their **sum** can be evaluated in soft-O(N^(1/4)), instead of requiring an output or loop for each of the Θ(√N) offsets. This does not contradict a lower bound for exhaustively visiting those offsets, nor does it recover their individual values faster than writing them down.

[Executable replay](https://github.com/Sodelin/Research-Commons/blob/2de11f3b67a55735ec1831c406163914a6a906ae/research/2026-12-09-growing-grid-offset-batch/check.js): 432 exact literal band controls with spacings 1 through 512, plus split-band checks at larger depths and spacings. For the actual witness h=10,j=11, independently evaluated all 512 individual offsets to verify the same total **3,572,891,280**. The independent per-offset traversal reused 14,541 distinct overlap states; the aggregate used at most 870 and 113 partial states for its two cutoffs and 1,218 shared full-rectangle states, 2,201 summed states versus 14,541. This is a state count, not a wall-clock speed claim.

**Structural lesson.** Grouping by the downstream query replaces the big residue table precisely where the grid and the physical window constrain the same key from opposite sides. The next useful question is whether the few *weighted aggregates* required by the seed Fourier proof can be expressed this way; arbitrary individual offset values are a different query.
