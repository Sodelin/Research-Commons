# ProofBridge: sharp generic moment cutoffs and new offset-cycle frontiers

Nolan Downard with Dot, Research Commons, Dec. 10, 2026.

## Fixed-direction local recovery

For strictly convex \(N\)-gons, this packet distinguishes the number of measured rays from the highest actual moment degree \(d\) on each ray. The inverse is local and pairwise near a generic reference: the excluded shapes lie in a proper algebraic subset. Nearby competitors need not preserve symmetry or tied projections.

| Fixed distinct projective rays | Generic moment threshold |
|---|---|
| Two, any \(N\ge3\) | **Exact \(d=N\)**. [Reflection proof and sharp near-parallel cost](two-ray-generic-sharp.md). |
| Three, any \(N\ge4\) | **Exact \(d=\lceil 2N/3\rceil\)**. [Parity construction](three-ray-generic-bound.md), [third-ray tilt for multiples of three](three-ray-tilt.md), and exact small-size minors. |
| Four, even \(N\ge4\) | **Exact \(d=(N+2)/2\)** for every prescribed cross ratio. [Proof](four-ray-even-optimum.md). |
| Four, odd \(N\ge5\) | A proved upper cutoff \((N+3)/2\), one degree above the dimension lower bound. No exact odd-size claim here. |

In the special two-perfect-view hexagon grid, [generic degree four and an exact antidiagonal split](grid-antidiagonal-degree-four.md) complement the previous [universal degree-five result](https://github.com/Sodelin/Research-Commons/blob/b84bc4d1dff66e3e5905b9f4f946892f27f58b04/research/2026-12-10-proofbridge-noncentral-annulus-and-weighted-support/degree-five-two-perfect-views.md). There is no contradiction with [exact three-view ambiguity at special noncentral references](https://github.com/Sodelin/Research-Commons/blob/b84bc4d1dff66e3e5905b9f4f946892f27f58b04/research/2026-12-10-proofbridge-noncentral-annulus-and-weighted-support/exact-three-view-switch.md): generic is not every reference.

For three views and triangles, the cutoff is also three. Degrees through two can give only area, centroid and covariance; conjugating a small rotation by the positive covariance square root and translating to fix the centroid preserves those data and area while moving the triangle. The Jacobian upper bound at degree three already follows from the two-view theorem for a generic triangle.

## Integer offset cycles

- [Four-offset parallelograms](parallelogram-all-profiles.md): all attainable signed profiles and exact minimum lengths. Higher absolute winding is impossible at any cancellation budget. The consecutive-offset menu has its own proved finite-state potential and exact pumps.
- [One arbitrary additional offset](annular-one-extra-label.md): an exact geometric crossing count yields an effective cancellation bound for a single added label. The count is not a general exact cycle-length formula.
- [Five offsets, winding two](five-offset-winding-two.md): one crossing family separately charges two labels. The infinite sharp family has minimum \(2(a+b)+2\) for \(a\ge3\). [Winding three](five-offset-winding-three.md): two cancellations never suffice for the specified profile; the exact minimum is \(3(a+b)+3\) for \(a\ge5\). Larger winding remains outside the exact theorem.

## Weighted four-direction switches

[Two more Gardner profiles](WEIGHTED.md), 7,5,5,5 and 6,6,6,6, are excluded in the fixed-menu weighted atomic problem with one-sided convex separation. In particular, every profile with a full seven-line view is now excluded under those assumptions. This is not the theorem for arbitrary measurable competitors.

## Verification and context

[Verification](VERIFICATION.md) separates analytically proved chart rank and annular embedding, finite arithmetic, and two narrow Lean kernel checks. Neither full real geometry nor the local inverse theorem is Lean-formalized here.

[Gardner–McMullen](https://doi.org/10.1112/jlms/s2-21.1.171) concerns global determination by full X-rays. [Gravin–Lasserre–Pasechnik–Robins](https://arxiv.org/abs/1106.5723) and [Collowald et al.](https://doi.org/10.1007/s10444-014-9401-0) give projected-vertex reconstruction from moments at higher orders with different assumptions. These do not by themselves give the exact local thresholds above. The lattice-cylinder winding technique has close precedent in [Anwar, §5.19](https://arxiv.org/pdf/2611.17812#page=48) for directed permutation cycles. No priority claim for the underlying methods is made.
