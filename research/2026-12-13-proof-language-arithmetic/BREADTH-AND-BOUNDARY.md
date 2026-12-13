# From proof moves outwards: exact arithmetic, analysis, and the boundary

## Starting point and new receipt

The first inputs are the proof-body grammar (a local value x or one more application f to a body) and rules for composing and comparing finite proof terms, not arithmetic axioms, a clock, residues, or divisibility. [Prefix comparison](GaneaSuffixComparison.lean) gives a unique unmatched suffix whenever one body extends another. Substituting one proof action into another gives multiplication. Divisibility says a factor witness exists for that substitution.

[ProofBodyArithmetic.lean](ProofBodyArithmetic.lean), stock Lean 4.19.0, SHA-256 ab709e733ef0450bff56ecd94ae8025322e5150012de1982b989d1419af01aeb, rebuilds division and exact signed normalization directly on this grammar. It contains the previously published standalone action and comparison prefix.

- For every body and every nonempty candidate divisor, the program constructs a quotient body and remainder body, and a certificate that the remainder is shorter than the divisor. Lean checks full existence and uniqueness, not just supplied examples. The algorithm packages a quotient, remainder and unmatched suffix as internal state, so a tick/reset picture can be *read off* afterward; no clock or primitive division is supplied.
- The remainder is empty iff an exact substitution factor exists. The comparison certificate also normalizes a credit/debit pair onto one sign, and the two signs meet only at the empty body. This is not yet a complete signed ring or field.
- The printed theorems report no named axioms. The proofs still use the rules of Lean's inductive syntax and equality; there is no claim of this theorem internal to bare first-order logic or to Ganea's TC. There is no import of built-in natural numbers, divisibility, order or clocks into the object definitions.

## Breadth ledger

| Layer | Recovered result | What still has to be built from the new base |
|---|---|---|
| Proof actions | Splicing, substitution, observation-equivalence, comparison, unique quotient/remainder, one irreducible and exact divisibility test: checked in linked files | Canonicity for the full source proof calculus, not just our explicitly restricted grammar; internal arithmetic interpretation in a specified weak object theory |
| Signed quantities and rational arithmetic | Earlier signed cancellation on natural-number pairs; here signed normalization and zero overlap are checked again on proof bodies. Fraction equality is cross multiplication with nonzero denominator | Signed ring transport and well-defined rational operations and nonzero cancellation over the new body carrier |
| Complex algebra | Earlier Lean check of i²=−1 on integer pairs, and hand construction of exact Gaussian rational arithmetic. Complex algebra does not require real completeness | Rebuild Gaussian rationals from the new fraction interface; prove inversion uses nonzero squared norm. Complex limits need a separate completion |
| Finite calculus | Recovered exact telescoping identity and a hand uniform-mesh example for F(x)=x²: the sum of increment errors is 1/n on [0,1]. Earlier general exposition used the mean-value theorem, not a proof of it from scratch | Port finite differences and summation into the exact fraction layer and prove the finite error algebra without a calculus import |
| Real limits and integration | Recovered prior reported local union-of-cuts least-upper-bound check; a construction with a chosen representation, not completeness from finite syntax. [Constructive Riemann integration prior work](https://arxiv.org/abs/0809.1552) uses controlled approximation | Choose and state a completion principle; prove a rational error bound and convergence modulus for the calculus test cases. Arbitrary partitions with a uniform estimate are stronger than a single fixed mesh |
| Complex analysis | Exact pair algebra and finite identities are groundwork, not complex analytic continuation | Uniform convergence, tail bounds, and uniqueness of continuation with stated domains/imports |

“Recovered” is the scope of the earlier statement, not a fresh replay of code that is not linked here. For the calculus example, the hand identity is algebraic: (x+h)²−x² = 2xh+h² and each h=1/n. The finite aggregate error is exact; promoting it to a real integral calls on a completion/limit interpretation. The published constructive work is a baseline, not a novelty claim.

## A stronger target than the baseline

[Ganea](https://www.cambridge.org/core/journals/journal-of-symbolic-logic/article/abs/arithmetic-on-semigroups/779B0E652279473C7AA205A44256564E) proves mutual interpretability of specified weak theories. Our executable divider is a distinct *kind* of result, but by itself is not a proof-theoretic strengthening or a new theorem about those theories. A defensible comparison would state an exact object theory for proof actions, prove that one can translate both a witness-producing program and its internal existence/uniqueness argument there, and identify a precise smaller fragment where that theorem fails or supply an exact conservation result. Test this first on division, then on arbitrarily large certified irreducibles. For analysis the parallel test is to isolate the first point where finite policies stop sufficing and an explicit convergence or completeness principle enters. No novelty or submission claim.
