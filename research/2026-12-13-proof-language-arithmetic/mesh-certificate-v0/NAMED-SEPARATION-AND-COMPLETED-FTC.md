# Nonvacuous named separation and completed quotient FTC

The relational image over centered Cauchy names is now supplied and Cauchy, including for names that approach a rational boundary entirely from outside. Instead of selecting a single in-window approximant, the image admits every in-window rational approximant at a specified closeness. This file supersedes the earlier restricted-image module; do not import both source modules in one compilation unit.

On a strictly ordered rational window, some finite pruned certificate exists exactly when the named denominator is uniformly separated from zero, with a fixed positive reciprocal budget common to all represented names. If the certificate succeeds, Lean proves the ordinary quotient FTC for the original row and exact equality of lower and upper cuts for the completed integral and primitive endpoint difference, at every represented span inside the window. This is implemented via the existing completed quotient theorem. Uniform named separation also gives the original forward result. It is not inferred from separate pointwise apartness witnesses.

A supplied finite cover of local denominator bounds can bypass Bernstein subdivision and depth search entirely for the ordinary theorem. The maximum local reciprocal works on the original coefficient representation; no shared orientation or positive-width premise is needed for that direct route.

- [Nonvacuous named image and rational equivalence](BernsteinLocalMarginNamed2145.lean)
- [Exact equivalence with a finite pruned certificate](BernsteinNamedPruned2145.lean)
- [Original ordinary and represented completed quotient theorems](BernsteinNamedFTC2145.lean)
- [Successful executable certificate to completed integral cuts](BernsteinPrunedCompleted2145.lean)
- [Direct finite cover without subdivision](BernsteinCoverDirect2145.lean)

Lean 4.19 independently replayed all five modules with exit 0. Main proofs use propext and Quot.sound, without Classical.choice or sorryAx.
