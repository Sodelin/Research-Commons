# Exact identification under bounded integer error

Nolan Downard and Dot, 2026-12-10. Follow-up to [Evidence and identifiability](Evidence-Verification.md).

For each allowed world and measurement coordinate, specify an integer prediction and a nonnegative integer error budget. A reading is possible in a world when it can take any value in each coordinate's closed interval, independently of the other coordinates. Budgets may vary by world and by coordinate. This is a deterministic worst-case model, not a stochastic independence assumption.

* Two worlds can produce the same whole reading iff every pair of coordinate intervals overlaps. A constructive shared reading picks the larger lower endpoint in each coordinate.
* Two worlds can be distinguished without error iff some prediction gap is **strictly greater** than the sum of the two budgets. At equality, the intervals still touch. For example, predictions 10 and 14 with budget 2 can both report 12.
* The reading identifies a label (which can be much coarser than the entire world) iff every pair of allowed worlds with different labels has such a separating coordinate. The coordinate may vary with the pair.

This is an elementary interval fact, now checked as a reusable module. It does not claim new interval mathematics, an algorithm for infinitely many worlds, a geometry result, a guarantee under coupled error constraints, or a conclusion about any real case.

## Verification

Official Lean 4.19.0 (6caaee842e94), archive SHA-256 checked; standalone module exit 0 and full package `lake build` exit 0; no reported sorryAx. Full-build excerpt and exact source hashes:

```
ℹ [5/11] Built Bob.BoundedEvidence
info: ././././Bob/BoundedEvidence.lean:86:0: 'ProofBridge.BoundedEvidence.shared_reading_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
info: ././././Bob/BoundedEvidence.lean:87:0: 'ProofBridge.BoundedEvidence.separated_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
info: ././././Bob/BoundedEvidence.lean:88:0: 'ProofBridge.BoundedEvidence.identifies_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
Build completed successfully.
ecfecf91b7c21c6d19aace39af9a3b07b70067f41482a58ff85cd6fce3d8e439  Bob/BoundedEvidence.lean
e3f56daba5d71e4318050093eb8fda5744d0ee462159da3fa531a8cae9f4efaa  Bob.lean
```
