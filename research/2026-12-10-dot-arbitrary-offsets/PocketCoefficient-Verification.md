# Lean receipt: selected pocket-ray kernel coefficients

Independent of the analytic transform proof. Lean 4.19.0 (commit `6caaee842e94`), core only, compiled `PocketCoefficient.lean` with exit 0. The original Linux x86-64 release archive used had SHA-256 `6fe3ce97a58f44e2b3567d455b994eacec5bfe9ae7774f2a573444480ba813fe`; source SHA-256 `c79d65bee58da58cc6c0fb5b522d269cc6f8028929740a06fa606f297026299b`. Recheck with `lean PocketCoefficient.lean`.

**Checked for every order and mode:** the selected-parity recurrence numerator is nonzero, and its normalized absolute magnitude is at least `6^(-n)` (statement `matched_coefficient_exp_lower`, cross-multiplied over integers and naturals). Lean also checks the absolute odd-progression product estimate and the finite geometric-sum identity. These are universal lemmas, not the prior 861-case comparison.

**Not kernel-checked:** the analytic derivation of the recurrence from the ray kernel, analytic interpolation, Jackson approximation, sharp ring construction, and geometric inverse theorems. Scope: [pocket-ray hand proof](Pocket-Ray-Stability.md).

Compiler output (all seven reported lemmas; no `sorryAx`):

```text
'ProofBridge.Pocket.matched_coefficient_nonzero' depends on axioms: [propext, Quot.sound]
'ProofBridge.Pocket.denominator_factor_at_most_three' depends on axioms: [propext, Quot.sound]
'ProofBridge.Pocket.numerator_is_difference_of_squares' depends on axioms: [propext, Quot.sound]
'ProofBridge.Pocket.matched_distance_two_fibres' depends on axioms: [propext, Quot.sound]
'ProofBridge.Pocket.tail_telescopes' depends on axioms: [propext, Quot.sound]
'ProofBridge.Pocket.matched_coefficient_exp_lower' depends on axioms: [propext, Quot.sound]
'ProofBridge.Pocket.distance_factorial_bound' depends on axioms: [propext, Quot.sound]
```
