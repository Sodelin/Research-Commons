# Adaptive guards and hidden-root fast paths

The exact controller now tries an original endpoint test, a verified quadratic vertex candidate, and a finite schedule of pruned guards. If these miss, it computes squarefree support once and tests its endpoints. A support sign change produces a certified named zero on the original row, including roots hidden by even multiplicity. If that also misses, the full original solver continues using the already computed basis. Neither bounded misses nor same-sign endpoints are treated as proofs that a root is absent.

The half-root of (1−2x)² is found as an exact rational vertex. The rationally positive Pell polynomial (2x²−1)² dispatches to the verified squarefree-support root route; the old solver's preflight would request mesh scale about 2.62×10^119. The positive quartic 1+4(1−2x)^4 passes at depth 1 after missing at depth 0. A passed depth stays passed, so a schedule containing its maximum gives the same guard/miss classification as exhaustive enumeration through that depth, not necessarily the same first depth.

- [Fraction-free quadratic vertex and repeated-root identity](RawQuadraticVertex2210.lean)
- [Support endpoint test with original named root](SupportEndpointFast2210.lean)
- [Exact adaptive schedule and persistence](AdaptivePrunedExact2210.lean)
- [Locked fixtures and old preflight scales](SparseFixtureAudit2210.lean)
- [Integrated exact controller and Pell regression](AdaptiveRootGuard2210.lean)

Lean 4.19 independent replay exited 0 on all five sources. Main declarations use propext and Quot.sound only, without Classical.choice or sorryAx. No claim that all interior roots are isolated by endpoint support checks or that the remaining exhaustive fallback is fast.
