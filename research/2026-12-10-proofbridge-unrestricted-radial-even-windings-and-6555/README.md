# ProofBridge: unrestricted regular radial recovery, cycle minima, and weighted 6555 reductions

## Centroid and two radial moments for regular polygons

For every N≥3, the **centered** fourth-to-second polar probability-moment ratio is uniquely minimized by the regular N-gon up to similarity among positive-area convex polygons with at most N extreme vertices. The proofs are separate: [triangles and quadrilaterals](radial-triangles-quadrilaterals.md) (including exact PSD algebra), [pentagons](radial-pentagon.md) (two exact rational cap certificates), and [N≥6](radial-N6-plus.md) (hand flattening and clipping proof). There is no covariance or skewness assumption. Centroid and normalized **centered** radial moments of degrees two and four fix the orbit, and the two radial quantities are obtained by summing the corresponding rows on three equally spaced unoriented axes. Use centered projections or the known fixed reference center. The raw fourth sum cannot, by itself, recenter an arbitrary unknown origin.

Two independently chosen degree-N harmonic phases fix orientation on the orbit; do not assume a suitable pair is present among the three baseline axes. [Pointwise square-root stability is sharp for the three-axis orders 1,2,4 design at N≥5](sharp-three-ray-stability.md), even after two smooth orientation measurements. No pairwise Lipschitz claim for this design. The previous [few-axis packet](https://github.com/Sodelin/Research-Commons/blob/804fc2da18f9297c9d344882e4d7459e00ca1145/research/2026-12-10-proofbridge-three-axial-rays-odd-winding-and-6555/README.md) gives local minimum ray counts for N≥7 and unrelated cubic calibration results. No global minimum-ray claim is added for N≤6.

## Adjacent five-offset cycles

- [Even winding](even-saturation.md): when b=1, a≥2 and even m≥6, N≥(a+2)m+1. At m=4 the hand proof gives a necessary saturation pattern only. Additive bound, not equality or slope.
- [Exact winding four a=11…16](a11-a16-winding-four.md): using that necessary saturation pattern and an exact finite sweep gives N=4a+9 for those six a values. Not universal.
- [Exact a=2 straight ray](a2-straight-ray.md): for (2m,−3m,0,m,0) on {0,1,2,3,4}, N=ceil((11m−6)/2)+1 only at m=2 and equals the ceiling otherwise. Least eventual drift is +11 per two winding units starting at m=3.

## Weighted Gardner 6555

The [scope and dependency ledger](6555-assembly-index.md) excludes the sole-2:2 six on fixed Gardner under one-sided convex separation. The nonzero-tier sole-2:2 proof needs no hull assumption. With the prior split-six proof, all zero-tier branches are excluded under separation. The new no-hull nonzero split proof covers positive discrepancy count two, and count three with at least two five-views in the split span. **Nonzero split size three with at least two outside-span views remains open.** No general measurable-set result.

The replay uses exact rational/symbolic Python, native integer JavaScript and the [separate Lean arithmetic file](EvenPentagonArithmetic.lean). Lean checks only the even count arithmetic and simple pentagon rational margins, not incidence completeness, the interval cover or the analytic geometry. See each result and [the replay commands](REPLAY.md) for the actual coverage.
