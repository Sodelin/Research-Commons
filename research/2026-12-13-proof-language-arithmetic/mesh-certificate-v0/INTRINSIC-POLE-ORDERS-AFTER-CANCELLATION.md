# Intrinsic algebraic pole orders after cancellation

The computed catalog labels every retained pole by the first nonzero **formal derivative order of the reduced denominator** at that exact completed root. A label is positive, intrinsic to the polynomial and root, and unchanged by choosing an equivalent representative. The computed labeled entries are in bijection with the retained root classes of the earlier catalog. The reduced numerator is nonzero at each retained pole, and the original quotient still has its checked absolute divergence on the punctured domain.

The same name supports exact quantitative sign evidence for the reduced numerator and the first surviving denominator derivative. This is not yet a one-sided sign theorem for the quotient or a metric asymptotic estimate.

A separate checked additivity theorem states that when the common factor and residual denominator come with local factorizations over the **same** squarefree carrier of the root, their derivative orders add to that of the actual original denominator. Either order can be zero. Automatic extraction of the common local carrier is not asserted.

Regression: `(x−1)/(x−1)^3` gives label 2 at 1. The original denominator has order 3 with surviving derivative 6, the common factor has order 1, and the reduced denominator has order 2 with surviving derivative 2. A fully canceled denominator has order zero there. The executable catalog prints `[2]` for the partial cancellation and `[]` for full cancellation.

Lean 4.19.0 (6caaee842e94), five independent source replays exit 0. Main declarations use `[propext, Quot.sound]`, with no classical choice, sorry, or native-decision axioms. Residual denominator liveness uses no axioms.

```text
1c0aec14adeb80249e1d88bd55e2615308b44c346f20ea2282ba6bf35dc1d99a  ResidualPoleOrderCatalog2350.lean
04a2eaeb34eb57eeb30d5a5f9be4d340080d35d9f40e9f17e5a80c6488ea4a15  PoleDerivativeSign2350.lean
d52a5b865f6aa5d945043bf00f90c8907b74b502a358c9f7654dc1023daf1523  CancellationOrder2350.lean
df4923ffdaffa18affe254a96ee88456072cc15d4925308a39601f41eb5cc221  ReductionOrderFixture2350.lean
298be12b8851cc5661a4e5ec62f92679c6acc002edf9f14763941f781bf43023  PoleOrderReplay2350.lean
```
