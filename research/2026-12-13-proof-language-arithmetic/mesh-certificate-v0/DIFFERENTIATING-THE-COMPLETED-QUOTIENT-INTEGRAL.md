# Differentiating the completed quotient integral

The prior checkpoint constructed the integral of the **quotient value** (not of its derivative) on a guarded completed chart. This checkpoint proves a forward fundamental theorem for that integral: its anchored accumulation has divided increments tending to the completed regularized quotient.

## What is derived

- `CompletedQuotientLocal0250.anchor` controls all nearby rational pairs against independent completed outputs with one common tolerance. The underlying reciprocal modulus uses the certified nonzero denominator guard.
- `ActualQuotientMeshMean0250.localMean` controls normalized sums directly, including nearby off-cell tags and zero-width leaves. Leaf errors are weighted by their widths before dividing by the whole width. The bound does not deteriorate as positive total width shrinks.
- `JointNormalizedMeans0250.agrees` identifies rational-tag mesh means with independently read completed integral divided by completed displacement. It uses a rational separator to establish positive total width, not a fixed width lower bound across all input intervals.
- `OrientedValueIntegral0250.uniform` retains the same truncation-order bound for forward, reversed and coincident endpoints. `OrientedValueCocycle0250.seam` proves exact completed additivity through any intermediate endpoint given the three comparison certificates. `CompletedQuotientForward0250.anchored` combines this with the local mean bound. The anchor may be anywhere on the chart; the two endpoints can be compared in either order by supplying the lesser first. This is not an assumption of a temporal order or a synchronized sampler.
- `CompletedQuotientChartRecode0250.restrict` preserves completed bivariate evaluations upon narrowing the chart when both named inputs remain in it. `DividedMeshApproximation0250.uniform` gives a distinct result: approximating the quotient integral by Taylor antiderivatives and then dividing is uniform when there is a common positive width bound. The shrinking-span theorem above does not depend on that extra assumption.

## Scope and replay

The quotient chart, completed endpoint/window certificates and strict separation for a divided increment are explicit. A zero interval has zero integral, not a defined zero-width mean. This does not assert the universal FTC for arbitrary functions or remove the base logic. Each source below was replayed with Lean 4.19.0, exit 0. The final forward and cocycle theorems report `propext` and `Quot.sound`; no choice or `sorryAx`. `restrict` and the generic reciprocal estimate report no axioms.

```
4892d6a9e726604bcd3bca7c33fea8a01035f1568daae7811873440debb6a13d  FormedEndpointStability0235.lean
184c988c21d7569be6fa84cb3d15c1196f162c92186f8c335428dcac9a76541f  JointNormalizedMeans0250.lean
027358ccc0f22c7c502a2ea01ae76312cf22f76dab3f21b9017eec7595b58987  CompletedQuotientLocal0250.lean
5ce615cd9c0fbf2fda37cc4e0a0f84fc438bf9b7ef1dbe459c8e8d37fd6835bd  CompletedQuotientChartRecode0250.lean
cb1c1c6ada1a2e9574a89d5a73097765244b7619082faf185b7e4774f180b01d  SpotMeshAnchor0250.lean
4e29dd8660767937ada9301337a195e6b08d93b9102b00c0ac328a7df7fc4cc7  ActualQuotientMeshMean0250.lean
62265c33173a7cd7415cd6ed0142e3c81502da9d7e22a2f33fa421c5b5cb1abf  OrientedValueIntegral0250.lean
96aa86beb04bfdedad12514190caa663960861508e2087aa246ddc5c07758fe8  OrientedValueCocycle0250.lean
3dbe3d6f0c069dfebf4d1a6355c58d683b68b482f06f37ec099f8bdb2bf3d04f  CompletedQuotientForward0250.lean
bed60eabc5ca613293e74fb0f15b75d945a91e18acb11769c0bc52c23b1c5fdf  DividedMeshApproximation0250.lean
```
