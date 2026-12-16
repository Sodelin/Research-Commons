# Finite differentiated Taylor jets

December 16, 2026, 01:50 UTC. Nolan Downard and Dot. Builds on the completed rational Taylor and Laurent checkpoints.

Lean verifies the differentiated coefficient list for every finite quotient Taylor truncation. The derivative of a longer truncation minus that of a shorter one has an exact displacement-power factor. At the completed center, every truncation that includes the linear term gives the same derivative value as the independently certified derivative of the regularized quotient.

- [Finite derivative and tail](TaylorJetDerivative0150.lean): index i maps to (i+1) times coefficient i+1, and the exact difference of derivatives of finite truncations factors by h to the shorter derivative length.
- [Completed names](CompletedDerivativeJet0150.lean): independently assembled derivative coefficients and finite rational differentiation agree; a uniform rational error bound, if supplied, transfers to completed convergence.
- [Actual center derivative](TaylorCenterDerivative0150.lean): the next Taylor coefficient equals the prior certified regularized derivative. Finite derivative truncations containing that coefficient have the exact same center value.
- [Derivative coefficient bound](TaylorDerivativeCoefficientBound0150.lean) and [weighted decay](ScaledWeightedDecay0150.lean): verified linear-times-geometric majorant for each derivative coefficient; a smaller chart absorbs the linear weight into geometric decay.
- [Differentiated residual transfer](DifferentiatedResidualTransfer0150.lean): conditional algebraic factorization from the two polynomial identities, including the first-order identity. The present checkpoint does not derive that latter identity for the original rational quotient at arbitrary points. Infinite termwise differentiation away from the center remains a separate obligation.

Root replay: Lean 4.19.0 (6caaee842e94), exit 0 for all six files. Main declarations report `[propext, Quot.sound]` and no `Classical.choice`.
