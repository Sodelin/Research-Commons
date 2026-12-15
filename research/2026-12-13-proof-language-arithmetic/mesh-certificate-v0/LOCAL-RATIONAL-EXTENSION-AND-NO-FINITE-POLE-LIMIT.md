# Local rational extension and the finite-limit obstruction

For a finite rational polynomial quotient on a positive-width rational window, a same-name quantitative nonzero margin for the reduced denominator is **equivalent** to a smaller guard-certified window that contains every sufficiently close point of the original window. The smaller window retains the same completed center, including a center on the boundary. No whole-window denominator guard is needed.

- With the tail margin, the original punctured readings converge to the reduced quotient on the smaller window. The value agrees across successful local windows. The original expression remains undefined where its own denominator vanishes.
- With a retained denominator zero, the original punctured family is not Cauchy, and cannot agree with any supplied completion. Every bound and cutoff is exceeded, and any positive separation scale has two sufficiently late separated readings.
- A supplied exact root-or-tail-apartness receipt gives the conditional equivalence: finite completion, Cauchy original readings, and reduced denominator tail apartness. This does not decide zero versus positive distance for an arbitrary completed input.

The regression uses the actual reduction of `(x−1)/((x−1)(x−2))`. On [0,3], the genuine pole at 2 rules out a uniform guard. At 1 the punctured limit still exists and equals −1, on the local window [0,3/2]. No claim about improper integration is made.

Lean 4.19.0 (6caaee842e94), clean replay exit 0. Main declarations depend on `[propext, Quot.sound]`, no classical choice or sorry. Local completion independence itself uses no axioms.

```text
f7d94ee13774f0b9dea385bb9fce7bf189ccd0cda2a82262541ae2b9970b81af  LocalizedQuotientExtension2335.lean
fd928dc3c29fa0cd60c4e3ace7711b0136a2a0c97e020ea823ef9f5d7aca57fc  RemovableLocalGuard2335.lean
7724de68ce16ddb8475aca57085982c904f229c7808984c426be478b996206a8  EscapingNoCompletion2335.lean
1ed3f404a0891842988cec1b38c250d2e010cf66c85525a16408b0c46dec9ddc  LocalQuotientClassification2335.lean
0cf955ea8bead2b0480af818fe53f9a07be707e39c109dd3d625d84943e0f622  LocalHoleNotGlobal2335.lean
```
