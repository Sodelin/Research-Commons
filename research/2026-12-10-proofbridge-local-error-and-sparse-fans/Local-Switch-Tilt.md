# Tilting one view defeats every switch confined to the old neighborhoods

Nolan Downard and Dot, December 10, 2026. Hand result for the [published smooth four-view example](https://github.com/Sodelin/Research-Commons/blob/f91f6c3dfe7645ea47b6c140cc7f88385e1ccefc/research/2026-12-10-proofbridge-two-view-bounds/README.md), beyond the [fixed competitor's angular discrepancy](https://github.com/Sodelin/Research-Commons/blob/432f16d/research/2026-12-10-proofbridge-moment-and-flow-thresholds/Switch-Quantitative.md). This is a local support obstruction in the direction of [Gardner Problem 2.8](https://faculty.gardner.wwu.edu/Update%20Version%203_0.pdf#page=6), not uniqueness without a support restriction.

Use the old center labels in order of first coordinate:
- F: (−4,2),(−3,−1),(−2,−4),(−1,3),(1,−3),(2,4),(3,1),(4,−2).
- G: (−4,1),(−3,−2),(−2,3),(−1,−4),(1,4),(2,−3),(3,2),(4,−1).

Let A and B be the unions of closed radius-1/1000 disks at F and G respectively. Keep the normal-coordinate maps x, y, and −x+2y. Change the fourth from 2x+y to tx+y. For 0<|t−2|≤1/10, there do not exist nonzero finite positive Borel measures μ_F supported in A and μ_G supported in B with all four pushforwards equal. In particular, for any target containing A and disjoint from B, no nontrivial measurable competitor agreeing outside A∪B retains these four X-rays. This allows arbitrary new patch shapes, densities, weights, and support inside the old neighborhoods.

## From complete profiles to barycenters

At the old maps, the matched F→G label permutations (zero based) are
- x: [0,1,2,3,4,5,6,7];
- y: [6,7,3,2,5,4,0,1];
- −x+2y: [2,6,7,4,3,0,1,5];
- 2x+y: [3,0,1,5,2,6,7,4].

Each old common projected value lies at distance at least 1 from the next one. The first three maps project each disk into a radius below .003 interval. For tx+y an old center value moves by at most .4 and the projected disk radius remains below .003, since |x|≤4 on the centers and ||(t,1)||<3. Consequently, even after the tilt each old pairing has a private disjoint projected interval containing both of its disks' supports in that view. Equality of the full pushforwards implies equality of the matching disk masses and of their projected first moments.

Already the first three matchings connect the labeled disk graph: using x to identify F_i with G_i, a spanning tree on the eight labels consists of the edges (0,6),(0,2),(6,1),(2,7),(0,5),(2,3),(5,4), all from the displayed y and −x+2y permutations with edge orientation ignored. Nonzero equal profiles therefore force one common positive disk mass. Dividing projected first moments by it gives the exact original matching equations for the planar barycenters of the individual measures. The barycenters lie in their respective disks, because those disks are convex and closed.

## Matching-rank certificate

All four permutations commute with index reversal i↦7−i, which pairs antipodal old centers. Antisymmetrize by replacing each barycenter z_i by (z_i−z_(7−i))/2 separately on each sign. The linear matching equations hold afterward. Each new point remains in its prescribed disk (average of two points in that disk, one reflected). In particular this is not the all-zero solution.

Write the four independent F points of the antisymmetrized solution as (x_i,y_i), i=0,1,2,3; the other four are the prescribed negatives. The first two projections determine the G coordinates from the displayed permutations. The −x+2y equations then give
x_0=y_0−y_1+y_2−y_3, x_1=y_1−y_0, x_2=−y_0−y_1+y_2+y_3, x_3=y_2+y_3.
After substitution the tx+y equations on (y_0,y_1,y_2,y_3) have rows
```
[t+1, -t,   -1,  -2t]
[-2t, 2t+2, -t,   t ]
[1,   -2t,  t+1,  t ]
[-t,  -t,   2t,   2t+2]
```
The determinant is 2(t−2)²(2t+1)². Its values at t=−2,−1,0,1,2 are respectively 288,18,8,18,0, and the identity follows from the degree-four bound. For the stated t the determinant is nonzero, forcing every coordinate to vanish. This contradicts the prescribed disks. All center, permutation, connectivity and determinant data are exact integer calculations; the measure and barycenter arguments are hand proofs.


## Simultaneous perturbations: exact cross-ratio condition

This exact obstruction describes the full local menu locus, not only the single path t↦(t,1). Let all four ordered nonzero normals n₁,n₂,n₃,n₄ be sufficiently close to the old normals. Write n₃=a n₁+b n₂ and n₄=c n₁+d n₂; all of a,b,c,d remain nonzero. Set X=−a(n₁·p), Y=(b/2)(n₂·p). This invertible linear coordinate map T tends to the identity. The normalized four projection coordinates become X,Y,−X+2Y,tX+Y, with t=−bc/(2ad). Multiplying individual projection coordinates by a nonzero scalar does not affect their equality or the full variation norms of pushforward differences. Equivalently put

    R=det(n₁,n₃) det(n₄,n₂) / [det(n₃,n₂) det(n₁,n₄)] = bc/(ad).

This projective ratio is invariant under rescaling individual normals or a common invertible change. For a sufficiently small menu neighborhood paired projection bins remain disjoint, so the preceding argument in the new coordinates produces the same homogeneous barycenter system. Antipodal pairs of neighborhoods persist under T, and the antisymmetrized positive first moment configuration cannot vanish for a nonzero balanced pair. Thus a supported switch requires t=2, that is R=−4. The other determinant root t=−1/2 is outside this neighborhood and corresponds to a repeated projective direction.

Conversely, if R=−4 choose common disks of radius 1/4000 centered at the old centers in the X,Y plane. Their T⁻¹ images lie in the prescribed original neighborhoods when T is sufficiently close to the identity. They are translated ellipses forming two matched switch families. Equality of pushforwards through T follows from the exact old disk switch with the normalized directions; the common area scaling of T⁻¹ does not affect equality. Thus in a neighborhood of the original ordered menu, the supported-switch locus is exactly R=−4, even for measurable indicators. It says nothing about competitors differing outside the sixteen neighborhoods.

The [quantitative calculation](Local-Linear.md) also transfers. Choose the menu neighborhood so that T maps every old support disk within distance .002 of its corresponding old center, and |t−2|≤.1. The isolated-bin argument still works. Its projected-coordinate bounds can now be 4.002,4.002,8.006,8.406, so the same weighted residual bound 8.41E holds. The final barycenter-vertical estimate loses at most .002 W/2 from patch radii, leaving .499W−10E. Therefore E≥(499/9410)W|t−2|≥W|R+4|/38 for full variation summed over the four original projections. In the other direction the inverse-transported common disks retain the first three projections exactly and have fourth discrepancy O(|R+4|) at positive area bounded away from zero; this follows from L¹ continuity with the explicit bounded-variation translation bound for the disk chord. The ratio is the appropriate local transversal parameter, not a claimed invariant of all competitor supports.

Cross-ratio normalization itself is classical; see [Gardner–Gritzmann](https://doi.org/10.1090/S0002-9947-97-01741-8). This exact local ratio locus concerns the specific Gritzmann–Langfeld–Wiegelmann-derived switching configuration, not a rule for arbitrary two convex bodies or measurable competitors. Lean checks the finite determinant and multiplier coefficients, not the measure argument.
