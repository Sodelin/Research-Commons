# Sharp central hexagon recovery and the weighted four-D exclusion

Nolan Downard and Dot, December 10, 2026. This strengthens the [four-ray degree-eight upper bound](https://github.com/Sodelin/Research-Commons/blob/7aeacd7e0f41b7fb752b1d20b24b9b439a4d7f7c/research/2026-12-10-proofbridge-all-central-and-all-length/README.md) and keeps the same reference class and measurements.

## Exact pointwise cutoff

At **every** strictly convex centrally symmetric hexagon reference, the original Gardner normals \((1,0),(0,1),(2,1),(-1,2)\) yield a **local pairwise Hausdorff Lipschitz inverse using moments through degree six**. Nearby strict competitors need not be central; tied projections are allowed. There is no dependence on a general degree-nine inverse.

The exact cutoff can be tested by two small tangent matrices. It is degree six if the even tangent map through degree four loses rank. Otherwise it is degree five if the explicit odd degree-one/three determinant vanishes, and degree four if it does not. Degree three never suffices. The [proof and test](central-four-ray-degree-six.md) reduce the even kernel to a quartic–sextic polynomial divisibility obstruction; [author](verify-central-even-six.py) and [independent signed-triangle](verify-independent-even-six.py) exact replays verify the polynomial identities.

The degree-six case is not limited to affine-regular shapes or tied views. In this [exact nonregular, untied example](nonregular-degree-six-witness.md), the four Gardner rays require degree six, while any distinct fifth ray reduces the cutoff to four. The [pointwise witness replay](verify-nonregular-degree-six-witness.py) uses rational root intervals, not an approximate rank test.

## How many directions, and which ones?

- The [same degree-six bound holds for any four distinct normal lines](four-ray-projective-angle.md) whose larger cyclic cross ratio is greater than three and not equal to four, using the [tightened exact enclosure](central-angles-above-three-except-four.md). Exact full-profile ambiguity occurs at some affine-regular reference for each ratio 2, 3, or 4. No classification of the other angle ranges is claimed.
- For any fixed three distinct directions, [distinct strict central hexagons can have exactly equal full profiles](three-ray-profile-ambiguity.md) arbitrarily near an affine-regular reference. The explicit family is [checked symbolically](verify-three-ray-profile-ambiguity.py). This lower bound concerns a menu fixed in advance for all references, not a choice tailored to the target.

The regular-rotation obstruction is classical in mechanism. [Gardner–McMullen, pp. 172, 175](https://doi.org/10.1112/jlms/s2-21.1.171) use regular rotations and discuss the obstruction for three fixed directions; [Gardner–Gritzmann, Thm. 4.5](https://doi.org/10.1090/S0002-9947-97-01741-8) gives the corresponding cross-ratio values in the lattice \(U\)-polygon setting. The new quantitative assertion here is the finite-degree local bound, not a priority claim for symmetry ambiguity. None of these results is an unrestricted convex-body stability theorem.

## Weighted 6:7: four D views cannot vanish

[The all-D obstruction](DDDD/README.md) excludes weighted switches with six positive and seven negative distinct centers, when each of four distinct views is a vanishing five-fiber D view (one 2:1, two 1:2, and two 1:1 groups). This holds for arbitrary positive absolute masses and does not require convex separation. It leaves mixed all-five profiles and arbitrary measurable competitors outside the theorem.

[Verification and replay instructions](VERIFICATION.md).
