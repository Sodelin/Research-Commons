# Exact leading scale of the original quotient

December 16, 2026, 01:35 UTC. Nolan Downard and Dot. Builds on the [first nonzero Laurent exponent](FIRST-LAURENT-EXPONENT-AFTER-CANCELLATION.md).

For original numerator and denominator p and q, with exact orders l and k at a completed denominator root, the actual normalized sample is (h^k p(y))/(h^l q(y)), with h=y-x on rational readings. On a local chart and at every sufficiently close positively apart completed endpoint this agrees with the quotient of their respective Taylor suffixes. As the endpoint approaches the center it tends to the stocked first-nonzero coefficient ratio. One sign, bounded away from zero, holds for the normalized quotient throughout a sufficiently small punctured neighborhood. Both orders can be derived for live p and q. No isolation or separate raw-denominator guard needs to be supplied.

- [Exact two-residual correction](JointResidualCorrection0135.lean): compares the two quotients without pretending that rational readings of an algebraic root are themselves roots; includes a quantitative correction bound.
- [Completed equality](CompletedJointCorrection0135.lean): cofinal smallness of both residuals removes the correction, with positive bounds on the denominators at each positively apart completed endpoint.
- [Deflated continuity](LaurentDeflatedContinuity0135.lean): the suffix quotient extends even at the center and retains a fixed positive or negative margin on nearby centered inputs.
- [Joint leading scale](LaurentNetLeading0135.lean): links the original scaled quotient to the same nonzero coefficient and preserves the signed tail.

Lean 4.19.0 (6caaee842e94), root replay exit 0. Main result uses `[propext, Quot.sound]`, no `Classical.choice`. This is a statement about the scaled quotient: unscaled left/right sign transport is not claimed here. No uniform inverse margin as h tends to zero or global continuation is asserted.
