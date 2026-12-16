# Point-local forward FTC and completed means

`LocalLayerForwardFTC0235.forward` derives the two-sided derivative of accumulated integrals at a completed point from **local** oscillation. It requires supplied, Cauchy readings for the ambient integral, but no global continuity hypothesis. Both endpoints of the divided increment may move toward the point on the same or opposite sides, and the two orders give the same limiting slope. The target is the independent center name, not a chosen numeric representative. The condition can use a different graph layer at each precision. `local_iff` proves the condition is equivalent to Cauchy of the center readout when that readout is supplied.

`JointLocalMean0235.tends` establishes the underlying local mean estimate without assuming an ambient integral. Given a supplied Cauchy name for the integrand's value and point-local continuity, a single neighborhood controls all sufficiently late mixed-mesh means on rational approximations to completed endpoints. Their tags may be just outside their cells, and zero-width cells are allowed. The total positive width cancels after summing the errors. `supply` derives availability from dense tags and a strict separator for the completed endpoints; this mean estimate alone does not assert integrability at any fixed span. `RationalMeshMean0235.nearTag` gives the simpler in-cell form.

`CompletedIntegralMeans0235.atRoot` specializes to the moving-center guarded regularized quotient: the independently read integral from the earlier joint mesh is the numerator in the actual formed difference quotient, whose limit is the completed quotient-rule derivative. `CompletedPrimitiveMeans0235.bridge` identifies independent primitive differences with the completed two-point secant. It pins endpoint names to agreeing names with in-window rational samples to handle boundary representations without a sampler.

## Replay and dependencies

Lean 4.19.0 commit `6caaee842e94`, each source in order exit 0. Local-layer forward FTC and its criterion use only `propext`. Main rational mean and quotient-name bridges use `propext` and `Quot.sound`; no `Classical.choice`. This checkpoint does not remove the ambient-integral premise from the general forward theorem; the quotient case supplies that premise for its own joint readout.

- [RationalMeshMean0235.lean](RationalMeshMean0235.lean): `355a1f8a2fadc012105a04f917080f31b4a4f7fe684e3370c491c1ca0fba149c`
- [ChartDerivativeMean0235.lean](ChartDerivativeMean0235.lean): `7bf48ce347ae7ba7e5d36839c3ca91eff434fb9b5f27d7fd04801cec1a376bd8`
- [LocalTagOscillation0235.lean](LocalTagOscillation0235.lean): `4d3a0d1122da42b96d4ab71774469519a84f4798195360430c92a0050f829b5a`
- [LocalSpotMean0235.lean](LocalSpotMean0235.lean): `ee6110872afb86e7bc45c0256e9bc6b27135c52f53f8ff70f3d88bd8ccaa5227`
- [JointLocalMean0235.lean](JointLocalMean0235.lean): `c845ffd9a9b192c0de6ec7c342b111dcfd587c77ae5e00e910673a38914a6ad8`
- [LocalLayerForwardFTC0235.lean](LocalLayerForwardFTC0235.lean): `e0cfe14e58db3398f50ab3265929b018bc18213cc4212922af4a15f2145d444f`
- [CompletedPrimitiveMeans0235.lean](CompletedPrimitiveMeans0235.lean): `7ebfc9781b312b06a357d00021bf3a2ab7e59368dbf0c6e6c6ee85a75b49cecf`
- [CompletedIntegralMeans0235.lean](CompletedIntegralMeans0235.lean): `5efa49c0c4440c5734dd8df0afe4f33b98695935cf48d20c1fbed2f292762a27`
