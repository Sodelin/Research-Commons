# Laurent regular extension through a completed isolated pole

December 16, 2026, 01:20 UTC checkpoint. By Nolan Downard and Dot. Builds on [local Laurent convergence](LOCAL-LAURENT-CONVERGENCE-AT-COMPLETED-ISOLATED-POLES.md).

**Result.** For integer-backed rational rows, a positive-width chart, a live denominator polynomial, and a certified isolated completed denominator root of exact order k, `LaurentExtension0120.atIsolatedRoot` produces one chart where the original quotient minus its finite principal part agrees with the order-k divided Taylor remainder at every sufficiently nearby positively separated completed input. The same remainder is defined at the center, agrees there with Taylor coefficient k, and tends to that coefficient through independently completed inputs. No separate denominator or displacement guard is required from the caller at the puncture. The exact order here is that of the denominator, not a claim that the numerator does not cancel any principal slots.

- [Rational identity](LaurentRegularIdentity0120.lean): removing the principal part algebraically removes the inverse displacement; maintaining a guard on the regularized denominator is still necessary for the actual quotient readout.
- [Completed identity and conditional series transport](LaurentThroughPole0120.lean): exact agreement with the original quotient minus principal part, and transfer from the established Laurent convergence to the continuous remainder.
- [Center, continuity, and uniqueness](LaurentRegularCenter0120.lean): no isolation needed for the guarded remainder's continuity itself. Positive-width charts supply arbitrarily close apart rational points, even for a chart endpoint, giving unique local extension when the punctured values are supplied.
- [Generic cofinal limits](CofinalCompletedLimitUnique0120.lean): cofinally supplied approximants suffice for sequence limit uniqueness, finite shifts preserve limits, and a cofinal supplied common domain suffices for extension uniqueness. No selected sampling sequence.
- [Combined isolated-root statement](LaurentExtension0120.lean): one local chart, actual quotient identification, diagonal value, and continuity.

Root replay: Lean 4.19.0, commit `6caaee842e94`, exit 0 for all five files. The combined theorem and completed bridge report `[propext, Quot.sound]`; all three generic cofinal declarations report `[propext]`. No `Classical.choice` in those declarations. This is local and does not certify global analytic continuation, termwise calculus, or exact pole order after numerator cancellation.
