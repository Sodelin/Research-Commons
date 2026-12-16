# Integrating the quotient Taylor value series

This integrates the **regularized quotient itself**, rather than integrating its differentiated Taylor series as in the preceding result.

`IntegratedTaylorJet0245` constructs an explicit finite antiderivative with zero constant at the expansion center. The coefficient of degree i is divided by i+1 and moved to degree i+1. Lean checks the derivative correspondence, including at the translating center, and verifies exact finite integration on the original endpoint coordinates.
 
`CompletedQuotientMesh0245.complete` constructs the actual quotient integral as a supplied Cauchy mesh name for strictly separated completed endpoints in one guarded chart, with no prior integrability premise. `uniform` proves that the explicit finite antiderivative endpoint increments approach the integral with a single order cutoff across all these endpoints; `atRoot` derives the chart from the existing certified root and exact denominator order. `CompletedIntegratedSeries0245.nameAgree` constructs the completed name of the coefficientwise integrated series and identifies it with the actual integral.

The key comparison reuses the same grid and tag positions to witness width-weighted error. This does not tie mesh depth to Taylor order or require independent completed names to read the same samples. `UniformMeshCompletion0245` constructs Cauchy completion from one-way comparison of **all** actual readings with independently supplied Cauchy approximations.

`CompletedQuotientMeshSeams0245.seam` verifies exact additivity over two strictly positive adjacent spans using finite antiderivative telescoping and limit uniqueness. This is local to the regularized quotient and the represented mesh interface. It does not assert an integral across an uncanceled pole or any global series on all real inputs.

## Replay

Lean 4.19.0 commit `6caaee842e94`, each source in order exit 0. Main theorems use `propext` and `Quot.sound`, no `Classical.choice`. The generic transfer of a same-grid comparison to tracking is axiom-free.

- [IntegratedTaylorJet0245.lean](IntegratedTaylorJet0245.lean): `29b95118ed401046b7265b43af076357143a26b97726ea86a537b37d98f08430`
- [ValueJetMeshComparison0245.lean](ValueJetMeshComparison0245.lean): `b9f2e57d2ae77d8d5c07b77ab0bb56d9e8b2f7e9dbf12a79d7d32ff184d3fca7`
- [UniformMeshCompletion0245.lean](UniformMeshCompletion0245.lean): `eab3d2255e631d0f31652c56be7d63a6d9d79f64db451c8bbe266340b2234cfb`
- [CompletedPolynomialIntegral0245.lean](CompletedPolynomialIntegral0245.lean): `f1217b262e614dd8ee1020737d87072d8e5db4d6c2c2d65cc90a2dbe6b1a076e`
- [CompletedQuotientMesh0245.lean](CompletedQuotientMesh0245.lean): `f55359c1ce903b90cadf8e29377f9247225cbb904e0dba9cf340901f63f83c15`
- [CompletedQuotientMeshSeams0245.lean](CompletedQuotientMeshSeams0245.lean): `2e34e224227e8874af1c78370ffee95426f998c1e5784f32ea849b527c713fdc`
- [CompletedIntegratedSeries0245.lean](CompletedIntegratedSeries0245.lean): `f57c9e7edb13d3d5d72a1b5a26a73d6a6666551a640c508ec5ac3525ffd7ccff`
