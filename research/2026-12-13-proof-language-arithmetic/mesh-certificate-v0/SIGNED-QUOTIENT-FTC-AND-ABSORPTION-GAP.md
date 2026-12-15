# Signed quotient FTC and absorption gap

- `SignedQuotientDirected1835.lean`: any finite checked unaligned quotient tree gives the directed FTC at arbitrary represented endpoints, including coincident or reversed endpoints, after deriving exact seam corrections. A single rational-coefficient quotient needs only a positive quantitative lower bound or a negative quantitative upper bound for its denominator on the window; the certificate and precision scale are constructed. An uncertified pole or an uncorrected jump is not covered.
- `MasonRationalGcdAlias1835.lean`: one-way semantic coverage reverses the exact GCD divisibility relation, dual to LCM. Mutual coverage gives identical rational coefficients, including duplicate rows, reorderings, signed denominator aliases and the zero branch.
- `MasonAbsorptionGap1835.lean`: for `(p ∧ U) ∨ p` versus false, the pruned audit uses one post-pruning predicate call and returns a certified global minimum. Taking U as an n-fold conjunction of binary choices gives (2^n+1) unpruned probes with linear-size syntax. This is a probe-count separation; it makes no polynomial-runtime claim about generating or pruning the DNF.

Lean 4.19.0 independently replayed the three sources. Both calculus probes are axiom-free; the five arithmetic/Boolean probes use only `propext`.
