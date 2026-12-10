# ProofBridge: sharp regular projection counts, fixed-winding cycle laws, and complete weighted 6555

## Polygon measurements

- [Sharp number of normalized rays](sharp-normalized-ray-count.md): three are necessary and sufficient for the regular orbit for N≥5, even against any two full normalized profiles. Two calibrated rays suffice for N=3,4. This is not a lower bound for area-known raw profiles.
- [Two-ray exceptions and aliases](two-ray-low-vertex-even-moments.md), and [calibrated triangle/square recovery](two-ray-calibrated-triangle-square.md). Triangles use degrees through three in their two actual side normals; only orders 1,2,4 cannot certify a triangle at any pair. Squares can be certified by orders 1,2,4 on their actual side axes, even against other positive-area convex bodies. The exactly-four-vertex square diagonal exception needs **full profiles**, not those finite orders. Local pointwise estimates do not furnish an unconditional global noisy modulus.
- [Three calibrated rays for exact oriented recovery](three-ray-oriented-lipschitz.md): degrees through 2N−3, a pointwise Lipschitz estimate for globally small residual without an area floor, and local pairwise Lipschitz. The ray count is sharp for N≥5, not the degree.
- [Compressed polynomial expectations](three-linear-moment-summaries.md): two centroid rows and one reference-dependent polynomial expectation suffice with sharp pointwise square-root stability; [two continuous summaries are insufficient for N≥4](two-summary-winding-obstruction.md), so three are minimal there. For a fixed positive-area triangle, [two polynomial expectations are sufficient and minimal](two-polynomial-summaries-triangle.md), with sharp pointwise square-root stability. [One summary is insufficient without centering](one-scalar-translate-obstruction.md). These scalar counts are not ray counts.

## Adjacent cycle gaps

[Safe-gap contraction](gap-contraction-m4.md) and [inverse insertion](gap-insertion.md) preserve signed role histograms. For each fixed winding m, beyond the sufficient gap bound max(7,7m−6), the exact minimum is affine in a, with slope m and an excess depending only on m. This is not a statement about growing m or the least such threshold. At m=4 the exact lower holds for all a≥2; the matching construction gives N_a(4)=4a+9 for a≥5. The a=2 law is [separately published](https://github.com/Sodelin/Research-Commons/blob/1bc0685494b4ad2e9db8f6f23436a3cbbe60127d/research/2026-12-10-proofbridge-unrestricted-radial-even-windings-and-6555/a2-straight-ray.md); no additional exact a=3,4 claim here.

## Gardner weighted profile 6,5,5,5

[Complete audited branch ledger](weighted-6555-complete.md): no signed weighted 7:7 switch of the given line profile for the fixed Gardner menu under one-sided convex separation. New final size-three split branch has two exact positive role charts and no full labelled incidences, by both replay and the terminal hand argument. No general measurable-set or unrestricted support claim.

Lean checks only integer fallout from the gap cutoffs and the half-polygon vertex bound. See [replay commands](REPLAY.md); the incidence, topology and geometry are not fully kernel-formalized.
