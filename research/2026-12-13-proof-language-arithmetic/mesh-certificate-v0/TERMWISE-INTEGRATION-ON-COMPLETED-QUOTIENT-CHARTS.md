# Termwise integration on completed quotient charts

Fix a guarded chart of the regularized quotient, with an arbitrary completed expansion center. For strictly separated completed endpoints, `ParametricTaylorFTC0230.finite` identifies the derivative-jet integral at order m with the endpoint difference of the **same** value polynomial, of length m+1. The integral is the joint mesh name; its tags read the exact finite derivative polynomial. A uniform cutoff over all rational center samples is proved for each finite order.

`termwise` proves that these finite integrals converge to the integral of the actual quotient-rule derivative. The order cutoff is independent of the completed endpoints. The order alignment is explicit: a value prefix of length m+1 has differentiated prefix of length m. There are two checked paths:
1. The endpoint differences of the finite value jet converge uniformly in truncation order; finite FTC identifies each of them with its derivative-jet integral.
2. `termwiseFromGrids` uses cofinal same-grid witnesses. Replace every actual derivative ordinate by its finite jet ordinate without moving the tags. The geometric error is multiplied by total interval width, not by cell count, and imposes no coupling of mesh precision to jet order in the comparison. Cauchy comparison transfers the result to independent completed mesh readings.

`atRoot` derives the chart from a certified denominator root and exact order. `UniformTaylorPair0230.paired` gives one common order cutoff for the pointwise derivative and endpoint increment estimates for that same polynomial.

This is a termwise-integral theorem for local differentiated rational quotient expansions, not arbitrary power series, unregularized poles, or a proof of forward FTC for arbitrary integrands. The mesh theorems in this checkpoint use positively oriented, strictly separated endpoints; the earlier actual-derivative integral also has reversal and zero cases.

## Replay

Lean 4.19.0 commit `6caaee842e94`, each source below exit 0. Principal declarations: `propext` and `Quot.sound`, no `Classical.choice`. The generic parameterized mesh layer uses only `propext`.

- [ParametricMesh0230.lean](ParametricMesh0230.lean): `76843f1a44d79285c0de5aae708ff91f24eb157b0ca2027ba8bca06fcb1cdd56`
- [FiniteTaylorJetFTC0230.lean](FiniteTaylorJetFTC0230.lean): `88f6b1d48902371c4eab309fde479bcb9c519a5f30980c6bfd8381ebbdec910b`
- [ControlledTaylorJetFTC0230.lean](ControlledTaylorJetFTC0230.lean): `667193ab7eeacdaa77b8d03e07264fe243b0e28b4b89b72b410213ab05d17653`
- [DerivativeJetMeshComparison0230.lean](DerivativeJetMeshComparison0230.lean): `979ddaa2ba5d1f6efbc5c4656822ba5768adde27daddafb43df352e3a8d4434a`
- [DerivativeJetMeshNear0230.lean](DerivativeJetMeshNear0230.lean): `99ff440e3bc42764dae5d6e0b4b52af48255daf67f92a2e629072a7ddb24dd8a`
- [UniformTaylorIncrement0230.lean](UniformTaylorIncrement0230.lean): `28d1a2c3b579b51fd4f8faa33dd3a1c0b6b59a870feed7d01408209572d1e1db`
- [ParametricTaylorFTC0230.lean](ParametricTaylorFTC0230.lean): `67d20f49d55079b418ab502f7d6db027d478b58d5c489e78a06bce5824781dfa`
- [UniformTaylorPair0230.lean](UniformTaylorPair0230.lean): `f14f8190690adcea08eb4f687c907f8438dadd70d6e851470deed1016e4511f6`
