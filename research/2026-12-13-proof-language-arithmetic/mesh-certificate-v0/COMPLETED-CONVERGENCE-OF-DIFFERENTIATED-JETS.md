# Completed convergence of differentiated Taylor jets

December 16, 2026, 01:55 UTC. Nolan Downard and Dot. Builds on [finite differentiated Taylor jets](FINITE-DIFFERENTIATED-TAYLOR-JETS.md).

On a single positive-width contracted chart about a certified completed denominator root, the differentiated Taylor truncations of the regularized quotient are uniformly Cauchy and have a supplied, Cauchy completed limit at every completed input in that chart. At the center the limit agrees exactly with the separately certified derivative. The proof does **not yet** identify the limit off-center with the quotient's derivative. No selected approximation sequence or `Classical.choice` is used.

- [Rational finite tail](TaylorDerivativeCauchy0155.lean): an explicit geometric budget bounds the difference of any two nested differentiated finite jets. The sum bound is obtained from finite arithmetic, not an assumed infinite sum.
- [Contracted chart](DerivativeSeriesChart0155.lean): a single radius ensures coefficient mass, denominator head guard, and quarter contraction, independent of truncation order.
- [Cofinal guard transport](DerivativeCofinalGuard0155.lean): common rational witnesses imply a completed Cauchy bound even when the rational guard cutoff changes with the order.
- [Generic geometric transfer](CompletedSequenceGeometric0155.lean) and [generic limit construction](CompletedSequenceLimit0155.lean): an eventually close rational reading defines the completed limit with no choice of one reading per order. Generic completeness and uniqueness use `[propext]` only.
- [Derivative series limit](DerivativeSeriesLimit0155.lean): packages the chart, convergence for every completed input, and exact agreement at the center.

Root replay: Lean 4.19.0 (6caaee842e94), exit 0 for all six files. Main series theorem uses `[propext, Quot.sound]`. Differentiation of the original regularized quotient at arbitrary nearby points, and termwise integration, remain separate obligations.
