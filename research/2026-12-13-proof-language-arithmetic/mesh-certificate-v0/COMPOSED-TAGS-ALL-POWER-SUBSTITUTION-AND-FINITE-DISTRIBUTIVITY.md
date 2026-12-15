# Composed legal tags, finite distributivity, and a sharp Mason family

## Analysis

`RelationalPullComposition1715` proves that two actual weighted graph substitutions can be flattened into one relation. The flattened relation retains a *single* compatible intermediate coordinate and ordinate. Local chart monotonicity is sufficient to transport equality between rational encodings; no global alias law or chosen representative has to be supplied. The flat and nested relations give the same finite meshes and exact integral. The theorem also applies at arbitrary represented endpoint pairs by using the two actual inverse charts; no endpoint order is selected and no new cell bound for the composite is needed. The separate tag-density and error bounds of the two stages remain. `PullCompositionCoupling1715` verifies that dropping the shared intermediate ordinate is unsound: each stage independently has a witness, but the first returns 1 and the second requires 2.

`FinitePowerSecant` constructs the exact rational divided slope for each positive power from a finite geometric recurrence, including the derivative value on the diagonal. `PowerTagError` gives the actual rational estimate for a cell inside [0,1]: at any legal tag in that cell, the divided slope differs from the derivative there by at most (n(n-1)) times the cell width (for exponent (nge2)). It uses exact product denominator stocks rather than a choice of recoding.

## Arithmetic

`MasonFiniteDistributivity1715` proves that the actual total polynomial GCD and LCM distribute over arbitrary finite folds, including both empty identities. `MasonFiniteRectangle1715` gives append and flatten laws and both rectangular expansions: for example, the GCD of two LCM folds equals the LCM fold of all pairwise GCDs. These are coefficient equalities for raw lists, including zeros, not approximate or conditional lattice claims.

`MasonSharpFamily1715` proves that the actual Mason checker accepts ((X^n,1,X^n+1)) for every positive integer n. The maximum input degree is n and the exact sparse radical degree is n+1. Thus the strict degree bound has margin exactly one at arbitrarily high degrees. The Bézout construction uses the actual derivative and does not enumerate roots. This family has a constant summand and makes no claim about integer ABC.

`PowerIntegral` completes the local substitution theorem for all integer exponents (nge2) on [0,1]. The weighted source integrates and agrees exactly with the mapped target interval if and only if legal rational power preimages are locally dense, given target integrability. The bound (n(n-1)B,(mathrm{width})^2) is proved at each actual cell, and the amplitude (B) is derived from the target integral rather than supplied as a premise. This theorem is at rational subwindow endpoints; the fully represented order-free adapter for all powers is a separate follow-up.

Lean 4.19.0, commit `6caaee842e94`. Eight sources independently rebuilt, exit 0. Among 46 explicit probes, 30 have no listed axioms and 16 list only `propext`.
