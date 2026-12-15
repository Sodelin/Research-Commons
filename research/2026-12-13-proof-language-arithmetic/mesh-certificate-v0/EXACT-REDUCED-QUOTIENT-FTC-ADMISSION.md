# Exact reduced quotient admission for calculus

For any pair of finite rational polynomial rows and any nonempty closed rational interval, `ReducedQuotientFTC2325.total` distinguishes an identically zero denominator from a live one. With a live denominator it computes actual polynomial gcd cancellation, with exact division receipts and a Bézout identity for the residual rows. It then runs an executable denominator decision on the reduced interval, with no supplied guard or choice of roots.

- **Admitted:** the reduced denominator has no completed named root. The verified tree provides a positive uniform separation bound, sufficient for ordinary rational-mesh FTC and the completed endpoint identity for the derivative of the reduced quotient. On a positive-width interval the ordinary integral has a cut and forward derivative law, and its represented subintervals have the same lower and upper cuts as the reduced quotient endpoint difference.
- **Rejected:** there is a completed name where the reduced denominator and original denominator vanish, but the reduced numerator does not. This is a retained zero, not a claim here about all two-sided signs, a growth rate, or divergence of any improper integral.
- **Domain bookkeeping:** `ratioCross` preserves the ratio wherever both quotient readings are defined. The reduced extension is not an assertion that the original quotient was defined at a removed hole. The same-name classifier additionally accepts a residual-root receipt or a quantitative tail-apartness receipt; it is not an arbitrary equality oracle for completed names.
- **Root-panel bridge:** an empty complete root panel yields a verified guard; nonempty panels reject with an actual named-root witness. The adapter reuses the prior executable guard solver and does not claim a runtime improvement.

Regression: the actual compiler for `(x²−1)/(x−1)` removes the hole at 1 and the reduced fraction reads 2 there. For `1/(x−1)` the zero remains; the separate witness evaluates to exactly `n+1` at `1+1/(n+1)`. The original quotient denominator still fails every positive-width pruned guard on [0,2] in the removable-hole example.

Lean 4.19.0, exit 0 for all six files. Main declarations use `[propext, Quot.sound]`; no `Classical.choice`, `sorryAx` or native decision axioms. The arbitrary-input claim is restricted to finite rational polynomials and the checked calculus model, not arbitrary functions or improper integration.

```text
'CoefficientPole.ExactQuotientAdmission2325.run' depends on axioms: [propext, Quot.sound]
'CoefficientPole.ExactQuotientAdmission2325.exactAdmission' depends on axioms: [propext, Quot.sound]
'CoefficientPole.ExactQuotientAdmission2325.transfers' depends on axioms: [propext, Quot.sound]
'CoefficientPole.ExactQuotientAdmission2325.meaning' depends on axioms: [propext, Quot.sound]
20d18b2bf0892571f0abe211598d7e37f5d2bf9ace7e4c23aa569d879d02f788  ExactQuotientAdmission2325.lean

'CoefficientPole.EmptyPanelGuard2325.rejectsExactlyRoot' depends on axioms: [propext, Quot.sound]
'CoefficientPole.EmptyPanelGuard2325.compile' depends on axioms: [propext, Quot.sound]
'CoefficientPole.EmptyPanelGuard2325.acceptsExactlyRootfree' depends on axioms: [propext, Quot.sound]
'CoefficientPole.EmptyPanelGuard2325.guardFacts' depends on axioms: [propext, Quot.sound]
'CoefficientPole.EmptyPanelGuard2325.quotient' depends on axioms: [propext, Quot.sound]
'CoefficientPole.EmptyPanelGuard2325.FTC' depends on axioms: [propext, Quot.sound]
'CoefficientPole.EmptyPanelGuard2325.completedCuts' depends on axioms: [propext, Quot.sound]
'CoefficientPole.EmptyPanelGuard2325.positiveWidthPruned' depends on axioms: [propext, Quot.sound]
495727347469d4e1b1e93e92a71e015e8b3e6b6f805f51f3fe2741780b96b44c  EmptyPanelGuard2325.lean
'CoefficientPole.RationalReduction2325.ratioCross' depends on axioms: [propext, Quot.sound]
'CoefficientPole.RationalReduction2325.retained' depends on axioms: [propext, Quot.sound]
'CoefficientPole.RationalReduction2325.removable' depends on axioms: [propext, Quot.sound]
'CoefficientPole.RationalReduction2325.classify' depends on axioms: [propext, Quot.sound]
'CoefficientPole.RationalReduction2325.cofactorBezout' depends on axioms: [propext, Quot.sound]
'CoefficientPole.RationalReduction2325.reduce' depends on axioms: [propext, Quot.sound]
'CoefficientPole.RationalReduction2325.noCommonResidualRoot' depends on axioms: [propext, Quot.sound]
86775c5cb0e385584a71ffd1ed00a5bf31c373ca70c500edce9b0852ad413c06  RationalReduction2325.lean
'CoefficientPole.ReducedQuotientFTC2325.total' depends on axioms: [propext, Quot.sound]
'CoefficientPole.ReducedQuotientFTC2325.run' depends on axioms: [propext, Quot.sound]
'CoefficientPole.ReducedQuotientFTC2325.consequences' depends on axioms: [propext, Quot.sound]
'CoefficientPole.ReducedQuotientFTC2325.exact' depends on axioms: [propext, Quot.sound]
2cda60dbe29a616a72ffdb44de887f07823430656e1e8bf6ccf71b90bb54ab3b  ReducedQuotientFTC2325.lean
'CoefficientPole.ComputedHoleFixture2325.hole_at_one' depends on axioms: [propext, Quot.sound]
'CoefficientPole.ComputedHoleFixture2325.pole_at_one' depends on axioms: [propext, Quot.sound]
e59807a9b670897a65086d621d28c1878ce58c5578bf24622eb093cd48dfaeee  ComputedHoleFixture2325.lean
CancelledHoleAudit2325.lean: compiled successfully; residual_witness [propext, Quot.sound]. SHA-256 576b04a3f12e73c2b2c96b9d9fb1c2cfd583746773d9341a1be154a4bbfafd61.
```
