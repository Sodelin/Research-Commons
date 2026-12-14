# Hard-target pass: triangle cancellation and polygon winding

## What changed

1. **Actual uniform midpoint triangle.** [TriangleResidual](TriangleResidual.lean) derives the two coordinate error bounds from the exact Gaussian edge payments, rather than assuming a separate error budget for each block. [TriangleSupply](TriangleSupply.lean) builds those payments, their common positive integer stock, and the horizontal, vertical and diagonal midpoint tables from the affine grid itself. [TriangleMargin](TriangleMargin.lean) replaces the per-grid separation checks with one linear witness positive at all three vertices relative to the pole; a fixed positive rescaling then supplies every midpoint guard. For every positive grid resolution, both cleared boundary coordinates have magnitude at most twice the fixed shape budget times the common stock, divided by the square of the resolution. The stock may vary with resolution. No numerical testing replaces the all-resolution statement.
2. **Arbitrary closed polygon.** [Slit](Slit.lean) proves an exact identity for every alternating integer edge charge: the closed-polygon charge minus the signed east-ray crossing count times the counterclockwise unit-diamond charge is a sum of at most three guarded triangle defects per edge. The same theorem gives a linear bound in the number of polygon edges if all those local defects are bounded. Repeated vertices and crossings are permitted. [EdgeGuard](EdgeGuard.lean) proves that the integer linear edge guard is equivalent to the closed edge avoiding the rational pole. This is finite combinatorial winding bookkeeping, not an assumption that the analytic integral satisfies it.
3. **Independent checks.** [TriangleSeparator](TriangleSeparator.lean) checks a quantitative interior margin directly from barycentric weights and gives an explicit triangle whose edges miss the pole even though its interior contains it. [TriangleEdgeOrientation](TriangleEdgeOrientation.lean) proves that on a common positive stock, reversing a single midpoint cell reverses its exact receipt, and the receipt is unique once its midpoint denominator has positive norm.

## What still needs proof

The exact list of triangle defects is now generated independently of analysis. The next analytic step is to put *all* those faces and the reference loop on one compatible alternating contour readout and identify it with the existing strict contour names. Local midpoint reversal is checked; the finite global gluing, transfer from midpoint to arbitrary tags, and normalization against the reference diamond are not claimed here. This is not a full Cauchy formula or a new result on RH.

## Verification

Native Lean 4.19.0, commit `6caaee842e94`. Both specialist proofs were developed independently using GPT-6.3 Astra and replayed independently by the coordinator. This is a capability test on harder obligations, not a controlled comparison with another model. Printed main theorems use only `propext` and `Quot.sound`; `Slit.unit_hit` uses neither. No `sorry` or new axioms. Build prerequisites in this directory: GaussianReciprocal for TriangleSeparator; PairedContourJoin, then TriangleResidual and TriangleSupply for TriangleMargin; TriangleResidual for TriangleEdgeOrientation; Slit for EdgeGuard. Compile imports with `lean -o NAME.olean NAME.lean` and replay with `LEAN_PATH=.`.

| Source | SHA-256 |
| --- | --- |
| TriangleSeparator | `225a31e61fd7fe1e6292312956d6a018a515cb545ca16d85bd905dfda8b4acac` |
| TriangleResidual | `4253ba8692ad7857dee5b1f7e210fc7aef28baf2e56f8e7d74d8b09d7767a19a` |
| TriangleSupply | `9c8dca3cc4691c47bced30acaf49f7d1d2f1c695b16fbc5952b8226e4650364f` |
| TriangleMargin | `747d88dfa9a98685efaa216bfe171c70cfdc65c6d6e3db1ce1733693f3708607` |
| Slit | `3b8defa90a5cff250f55fd12429dad3f2fee467a5c7034737d2bb2a29df2916d` |
| EdgeGuard | `397214016cdb210dff885cb1bd2e98216873c38bee72e52df011f1698717e151` |
| TriangleEdgeOrientation | `a13841180d2db2e66dc4847fe838d33e3483dcbdadaf23c0616ef0126058438c` |
