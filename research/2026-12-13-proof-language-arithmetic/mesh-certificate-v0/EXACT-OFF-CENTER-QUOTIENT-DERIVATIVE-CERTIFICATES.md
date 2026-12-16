# Exact off-center quotient derivative certificates

December 16, 2026, 02:00 UTC. Nolan Downard and Dot. Builds on [convergence of the differentiated jets](COMPLETED-CONVERGENCE-OF-DIFFERENTIATED-JETS.md).

Lean verified the exact differentiated remainder for the actual rational quotient jets. After clearing the quotient-rule denominator, the difference between the derivative of an order-(m+1) truncation and the quotient-rule value has a displacement-to-the-m factor. The exact cleared identity needs the denominator head to be nonzero, but no inverse displacement or evaluated denominator. Separately, an exact scalar quotient secant between two arbitrary evaluation points has the quotient-rule value on its diagonal, with the expansion center held fixed.

- [Finite derivative rules](FiniteHornerDerivativeRules0200.lean), [differentiated cleared recurrence](DifferentiatedClearedJet0200.lean), and [the normalized jet certificate](DifferentiatedJetCertificate0200.lean) derive the exact arbitrary-order residual identity.
- [Residual mass and degree](ResidualDerivativeMass0200.lean) and [normalized residual bounds](NormalizedResidualBound0200.lean) bound the residual and its derivative by a common geometric base, with a fixed degree factor.
- [Geometric error bridge](QuotientDerivativeError0200.lean) converts the cleared discrepancy and its budget to an error bound using the positive quotient-rule denominator guard.
- [Guarded completed derivative target](CompletedActualDerivative0200.lean) supplies its Cauchy name and identifies the series limit conditional on the remaining uniform rational error estimate.
- [Fixed-list secants](HornerQuotientSecant0200.lean) and [off-center shifted secants](OffCenterQuotientSecant0200.lean) verify arbitrary scalar endpoints and the exact diagonal alias.

Root replay: Lean 4.19.0 (6caaee842e94), exit 0 for all nine files. Main claims use `[propext, Quot.sound]` and no `Classical.choice`. The ingredients are now checked; this checkpoint does not claim the full off-center completed derivative identification until the uniform bound is assembled and transported.
