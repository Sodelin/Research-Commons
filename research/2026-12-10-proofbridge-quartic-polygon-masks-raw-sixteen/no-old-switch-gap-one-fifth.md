# No old-exact measurable switch has gap at least 1/5 for the fixed quartic
This is a quantitative obstruction on actual competitors with a prescribed uniform gap, not a full uniqueness claim. The shape remains known old-nonunique.

Let K be the fixed quartic with A=21/2, and let E be any measurable set with its four old profiles. If \(\operatorname{dist}(z,\partial K)\ge1/5\) for almost every \(z\in K\triangle E\), then |K△E|=0. The distance is Euclidean in (x,y). The same no-switch gap threshold holds for any finite signed old-null atomic measure whose positive sites are in K, negative sites outside, and all sites have the prescribed gap. This bound needs no new raw moment, so applies in particular to the unresolved degree-18 candidate space. It does not exclude a switch with smaller or zero gap.

## Proof
Let F contain the open frozen regions from the **ten certified polygons** in `frozen-polygons-sixteenth-repair.md`: for any one polygon, its interior and the region strictly violating at least two edge halfspaces. Include also the open exterior of the old strip envelope, because sign compatibility and the old projection equations freeze it. By the old step score, all exact-old sign-box switches vanish on F.

For an old-exact sign-compatible bounded switch with essential gap η, its essential support itself is at least η from F. To prove this, convolve with a common nonnegative smooth probability kernel strictly positive in the open r-ball, \(r<\eta\). Every contributing translate stays on its original side of Γ. The smoothed switch is old-null, preserves signs, and may be scaled to the sign box, hence vanishes throughout F by continuity. An original essential support site y within distance <r of a point x in F would contribute a strict nonzero integral at x, with no opposite sign eligible to contribute. This is a contradiction. Take r upwards to η. The same argument starts from a finite atomic measure. Thus at each positive support point z of any proposed switch of gap η, the entire open Euclidean η-ball about z must avoid F and must lie inside K. The first follows from convolution, the second from the assumed boundary gap.

The replay `no-old-switch-gap-one-fifth-replay.js` certifies that no such z exists at η=1/5. It generates the exact polygon guards from the same two base triangles + rotations and two squares. The physical square and central reflection leave only two rational arm boxes to check:
\([2.6106,4.2]\times[-2.6107,2.6107]\) and its coordinate swap. The finite probe shifts comprise zero and 44 exact rational vectors of length 199/1000, formed from the signed Pythagorean directions
\[
 (1,0),(0,1),(3,4)/5,(4,3)/5,(5,12)/13,(12,5)/13,
 (7,24)/25,(24,7)/25,(20,21)/29,(21,20)/29,(33,56)/65,(56,33)/65,
\]
with duplicates removed. Every vector is strictly shorter than 1/5. Start with each arm box and bisect alternating spatial coordinates. A whole closed cell is rejected if a single probe shift places all of it strictly outside K by rational interval evaluation, or wholly in one known open frozen region by its strict rational guard. The acceptance does not need any rounding or assertion about curved boundaries beyond interval enclosures. Both arm trees are fully rejected: 277 nodes, max depth 15, 45 probes, no failed cell in each. Thus no positive support at that gap is possible. Zero total signed mass is an old consequence and then excludes negative support too.

This argument checks only necessary conditions on the location of a positive site, and uses them to exclude *every such location* at the pinned gap. It is not an approximation of an equality LP and has no zero-limit inference. Not Lean-compiled.
