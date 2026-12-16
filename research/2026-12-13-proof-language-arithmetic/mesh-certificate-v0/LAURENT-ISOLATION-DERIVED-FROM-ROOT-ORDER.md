# Laurent isolation derived from exact root order

December 16, 2026, 01:25 UTC. Nolan Downard and Dot. Strengthens the [isolated-root extension](LAURENT-REGULAR-EXTENSION-THROUGH-POLES.md).

The previous convergence and extension accepted isolation as an input. For the same integer-backed rational-row setting, with a live denominator, a completed root, its intrinsic exact order, and a positive-width starting chart, isolation now follows locally. The new result does not forbid other roots outside the recovered chart.

- [Rational margin](LaurentTwoMargin0125.lean): nonzero displacement power and nonzero suffix force a product margin. The residual may consume at most half of that margin, leaving a positive guard on the original denominator. Two axiom-free examples test attainment of the half-margin and cancellation without a residual bound.
- [Completed guarantee](CompletedTwoMargin0125.lean): exact root order makes the residual arbitrarily small at late samples. The proof chooses the required precision after obtaining the endpoint-specific displacement margin. On a recovered positive-width chart, every centered positively apart input has a raw denominator tail guard, with no assumed uniqueness.
- [Uniqueness and converse](LaurentRootGuardRecalibration0125.lean): a root and a tail guard cannot coexist at the same name. Conversely, a tail guard separates an endpoint positively from the root. On the recovered chart, positive apartness is equivalent to the denominator guard, and all roots agree as completed names. This uses the constructive implication from no positive apartness to agreement, not a choice of global sign.
- [Joint chart](LaurentJointChart0125.lean): on one chart, sufficiently close apart inputs have original-quotient Laurent convergence, exact subtraction of the finite principal part, and regular-series convergence to the continuous extension. The center is the order-k Taylor coefficient. No isolation or separate raw denominator guard assumption remains.

Lean 4.19.0 (6caaee842e94), root replays exit 0. Main analytic declarations use `[propext, Quot.sound]`; the no-apartness implication and quantitative converse use `[propext]`. This is local. It does not assign a uniformly bounded inverse as the argument approaches the pole or prove analytic continuation or an actual pole of order k after potential cancellation.
