# Proof language for arithmetic: build first, minimize in parallel

**Start here:** [Proof Language Family v0](FAMILY.md) is the maintained index of current results, evidence, and open gates. The original plan and early checkpoint follow below.

Research checkpoint prepared by Dot for the Research Commons project. It records existing checks, a new finite calculus check, and the boundary of the current claims.

## Two tracks, one acceptance test

1. **Build:** choose an explicit, expressive typed calculus with application, composition, and controlled copying. Keep it fixed long enough to derive working operations and their laws. Do not make a successful deletion of a rule a prerequisite to building the next tool.
2. **Reduce:** independently try to define away one primitive, derive one rule, or weaken one premise. Require an explicit translation preserving the capability at issue, or give a countermodel. A translation preserving only which propositions are provable can lose the behavior that makes a proof useful.
3. **Integrate:** merge a reduction only after it preserves each registered operation, its results, and any proof obligations using it. Record syntax, inference rules, mathematical premises, and metalogic separately. Organizing several rules under one name is not a reduction in strength.

“Zero arithmetic premises” means no arithmetic laws assumed *in the object language*. Finite proof terms, variable binding, equality, and meta-level structural reasoning are not “nothing.” Reports of no named Lean axioms do not erase kernel typing, data constructors, or recursion. No claim to derive ordinary arithmetic from premise-free, rule-free logic.

## Checked building blocks and next contracts

| Stage | Verified scope | Next contract |
|---|---|---|
| Proof actions | [Identity elimination](IdentityElimination.lean), [uniformity](DeductionUniformity.lean), [composition](CompositionConservativity.lean) | Keep behavior, not only derivability, when translating terms. |
| Natural-number operations | [Proof bodies](ProofBodyArithmetic.lean): addition by splice, multiplication by substitution, exact quotient/remainder and divisibility. [Finite-action equality](FiniteActionEquality.lean) gives the exact observation boundary. | Show equivalent executions in a stable certificate format; track recursors. |
| Prime and LCM structure | [Irreducible construction](FreshProofPrime.lean), [factorization](ProofBodyFactorization.lean), [canonical arithmetic and running LCM](CanonicalArithmetic.lean) | Transfer these exact operations to the separate arbitrary-cutoff comparison without treating representation as an estimate. |
| Signed and fractional values | [Signed cancellation and fraction representation](ProofFractions.lean) and the normalization in [ProofBodyArithmetic](ProofBodyArithmetic.lean). This is not a claim that all signed field operations have been replayed end-to-end. | Prove both-direction transport of signed addition, multiplication, rational quotient equality, and inversion. |
| Complex algebra | Pair blueprint over exact rationals: `(a,b)(c,d)=(ac−bd,ad+bc)`; `(0,1)^2=(−1,0)`; inversion uses the positive norm square `a²+b²` off zero. [Previous breadth audit](BREADTH-AND-BOUNDARY.md) separates earlier integer-pair checking from hand rational algebra. | Replay inversion and its well-definedness over the new fractions, not merely over built-in complex numbers. |
| Finite calculus | [ExactMesh.lean](ExactMesh.lean) verifies, on arbitrary ordered integer mesh widths, that the left-rectangle deficit for the square primitive is exactly the sum of squared widths, bounded by max width times total width. On [0,1], clear a common denominator N: the error is at most H/N. No calculus theorem imported. | Port the certificate to proof-body fractions, then add convergence with stated completion assumptions. This is a concrete finite calculus theorem, not the general fundamental theorem or complex analytic continuation. |
| Analysis | Explicit future layer: rational approximation and convergence moduli, chosen real completion, complex pairs, uniform convergence and uniqueness. | Prove dependencies in that order; analytic continuation does not follow from exact complex multiplication. |

## What the copying experiment actually showed

[Exact use and action-only copying](RuleBehaviorRange.lean) prove the same open judgments in the tested calculi. At the unary iteration type the exact-use policy always performs exactly one step; the copy-enabled policy performs any positive number of steps. [Balanced copying](BalancedPositive.lean) has the same exact positive range at that type. [Two ports](TwoPortTransport.lean) keep action composition available with one exact use per port; their externally identifying the two inputs does not create an internal copying rule. [Finite division](FiniteDivisionInterface.lean) also distinguishes having enough finite observations from having a program at a specified type.

Thus passing evidence into a function is an elementary execution rule. An operation such as addition need not be primitive if splicing/composition implements it and its laws are proved. But native passing alone is not a certificate that sharing, erasure, or an arbitrary iterate is available.

## Implementation order

- Keep the **object language** small and versioned. Specify terms, typing, and evaluation as data and theorems in stock Lean. The Lean definitions are not extra arithmetic instructions in the object language.
- Start with portable evidence for a single closed operation: input proof terms, typed action steps, output, and exact remainder. Lean validates decoding, typing, and the output equation. Keep the evaluator replaceable.
- Add a separate native Rust evaluator/checker only behind that stable interface. A generated Rust result is not the trust root, and this checkpoint contains no standalone Rust implementation. Compare the two implementations against the same certificates, including malformed and insufficient-capability inputs.

New ExactMesh replay: stock Lean 4.19.0, SHA-256 `fbd9e865d1c186ee29e197d64c14a9d77a43057c3145405a1d3f5c1c1a578a02`, exit 0. The three declarations print at most `propext` and `Quot.sound`; no `Classical.choice` or `sorryAx`. The Lean file visibly uses Nat and lists as its exact arithmetic model. Porting this result into the proof-body model is an outstanding obligation.
