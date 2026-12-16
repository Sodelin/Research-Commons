# First Laurent exponent after cancellation

December 16, 2026, 01:30 UTC. Nolan Downard and Dot. Builds on the [derived local Laurent chart](LAURENT-ISOLATION-DERIVED-FROM-ROOT-ORDER.md).

**Main result.** For live numerator and denominator rows and a certified completed denominator root, `LaurentOrderReadout0130.fromRoot` derives both intrinsic orders. If they are l and k respectively, the Taylor series of the denominator-normalized quotient has all coefficients below l equal to zero, with coefficient l nonzero and equal to the quotient of the original first nonzero stocked coefficients. Laurent indexing shifts the exponent by k, so the first nonzero exponent is l−k. The entire negative part vanishes if and only if the original punctured quotient has a finite completion. Zero numerator polynomials are excluded from this finite first-nonzero-order statement.

- [Order catalog](NumeratorOrderCatalog0130.lean): derivative order comes with a positive late guard at its survivor; the signed-index boundary agrees with finite completion and absolute divergence.
- [Rational recurrence](LaurentNumeratorOrder0130.lean): a nonzero denominator head preserves the exact first nonzero index of the numerator; the survivor is divided by that head.
- [Completed recurrence](CompletedNumeratorOrder0130.lean): cofinal near-list transport passes the finite recurrence to the completed algebraic center. The rational approximants are not assumed to be exact roots.
- [Leading sign](LaurentLeadingSign0130.lean): local numerator and denominator stocks give completed nonzero leading coefficient, with a stable positive or negative margin. The jointly regularized quotient's diagonal agrees with it.
- [Exact readout](LaurentOrderReadout0130.lean): packages the vanishing, survivor, and match to actual quotient completion.
- [Local root guard](LaurentRootGuardRecalibration0125.lean): the carried-forward addition identifies root status with absence of positive separation, and positive separation with the denominator margin. No decision procedure for arbitrary names is asserted.

Root replay: Lean 4.19.0 (6caaee842e94), exit 0. Main readout, sign, and completed transport: `[propext, Quot.sound]`, no `Classical.choice`. This is a local leading-order result, not termwise differentiation or analytic continuation.
