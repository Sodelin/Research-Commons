# Blind scale-removal comparison and four independent reductions

Base pin `76ad63d8a9afe1fc72bf8abca6269ba919be73ae`. Native Lean 4.19.0 on every result below; sources independently replayed, exit zero. Nothing here assumes a completed contour or proves analytic Cauchy or RH.

## Two fresh workers, same task: reduce scale before building a receipt

Both GPT-6.2 Astra and GPT-6.3 Astra, at the same high effort and pinned inputs, independently constructed one positive stock and one table of exact midpoint payment receipts valid for every positive coordinate scale on the reference side. Both proved that no single positive stock makes the *literal old evaluator* work across unbounded scales: it divides and rounds before cancellation. The new certificate does not retroactively change that evaluator, and is not a complete replacement for downstream APIs using it.

- [6.2 result](Scale62.lean): the certificate does not need diamond symmetry. It works on any edge with the stated base midpoint clearance, for every positive scale; diamond clearance is derived. The failure of the old evaluator is shown at every positive resolution for some scale at each fixed stock.
- [6.3 result](UniformDiamond.lean): the reference-side receipts pass through any nonzero Gaussian transform with positive integer squared norm, including rotation plus scale. It proves an exact divisibility iff for the old evaluator and failure whenever positive scale is at least the positive stock. The source's all-scale theorem uses the reference side and does not formalize a four-side conjunction.
- [Independent regression](ScaleDiscriminator.lean) shows the same exact payment at two scales and the old evaluator truncating it with stock left unchanged. [DiamondScaleCross](DiamondScaleCross.lean) proves exact agreement of the normalized whole reference readings at fixed resolution whenever the literal readings are separately valid, even with different scales and stocks.

Neither model uniquely found the core reduction. The differing generalizations are useful, but this one matched example does not establish a causal model effect or a general advantage for a mixed pair.

## Four separate 6.3 reductions

1. [PolygonStrict](PolygonStrict.lean) closes the signed polygon threshold connection for actual guarded uniform midpoint readouts, including negative crossings and exact zero. It combines the previously verified directed winding comparison with the scalar name; no new contour-completion assumption.
2. [TightStock](TightStock.lean) proves the necessary and sufficient stock criterion for exact cellwise payments: reduce each denominator by its common divisors with the two numerator components, then take the least common multiple. A zero-width cell costs one. [TightTriangle](TightTriangle.lean) verifies the preceding uneven-triangle error bound using the least positive common stock, with explicit remaining grid, tag and fineness conditions. This minimum is for individual cell receipts, not just the final sum.
3. [SubdivisionClean](SubdivisionClean.lean) gives an exact half-open crossing test for a three-point split. Rational subdivision is certified with the expected guard, and even an arbitrary finite detour has the same count if all points share one strictly separating half-plane. Individually guarded edges are insufficient. Tests include an inserted axis point.
4. [ProductName](ProductName.lean) constructs rational approximations for Euler's number through two natural-number recurrences, without a factorial library, log, exponential or a named transcendental constant. It proves nested rational brackets, an explicit Cauchy modulus and eventual separation by a positive rational margin from every nonnegative rational. Negative rationals are excluded by the positive approximants. The finished real-number object and identification with the standard exponential at one are not formalized here.

## Replay and hashes

No new axioms or placeholders. Main proofs print `propext`, `Quot.sound`, or fewer, with no `Classical.choice`. Use the original pinned dependency files and `LEAN_PATH=.` when compiling modules. PolygonStrict also needs the compatible `Bridge.olean` from [the previous matched 6.3 proof](matched-benchmark/astra63/Bridge.lean), alongside PolygonNames and SignedReadoutNames. TightTriangle imports TightStock and UnevenTriangle.

- `Scale62.lean`: `1cb7e59c73782539e2a7d58286910f371ab344adebb73a0345557d43c2d857b9`
- `UniformDiamond.lean`: `ac28875a9654ba205aa4b339296eb84441a0c80eedf44aed76e0276767b53879`
- `ScaleDiscriminator.lean`: `143cd3542a2f22b25c7f5d02f982204e40837c3726be396464f5815fa7bee8d3`
- `DiamondScaleCross.lean`: `f57ef54ecf8c24ccb02c83bbfc7d6b769e79408bc4368673392645d55c82473f`
- `TightStock.lean`: `7002d1851c761f1e0719039c96bea9f3d59f564471bca5bdf5bf1f886e120253`
- `TightTriangle.lean`: `6640cd410d277b9237c1335d1d392a5651e31ec36f5d1ca5b205851ca5e9c3f4`
- `PolygonStrict.lean`: `3616ba7ced667c2bcaa59ac4ec4b1d0be57f1bfa403ff061330622b94e7c5bb9`
- `SubdivisionClean.lean`: `793999669643347744983fdbce08302976c7f248e824d210936edcdf7a9e0de2`
- `ProductName.lean`: `458541d4458d7b1243844df9beca434602ceacdf9d8775dd83b09b87d597e2dc`
