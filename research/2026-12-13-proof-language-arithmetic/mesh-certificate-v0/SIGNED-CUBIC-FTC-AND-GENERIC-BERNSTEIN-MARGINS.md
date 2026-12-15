# Signed cubic quotient FTC and generic Bernstein margins

Lean 4.19.0 independently replayed all exact files below with exit 0.

- A successful negative cubic-control certificate now proves a negative pointwise reserve for the original raw cubic denominator throughout any strictly ordered represented rational window. The original quotient ordinary FTC follows for any polynomial numerator. The signed cubic budget interface computes the least integer satisfying the chosen certificate inequality for either sign. No positivity is asserted on a bounded miss or at a zero.
- Numerator sign reflection is now a reusable all-degree identity: the original stored common denominator is unchanged, evaluation reverses sign exactly, and exact zeros and reciprocal margins survive. This is distinct from sign-normalizing both the numerator coefficients and the stored denominator, which preserves the value instead.
- For the positive shifted cubic fixture of the previous checkpoint, the exact least accepted depth is 9 under the *stated* bound and search rule. An instrumented short-circuit count was 13 control tests at depth 8 and 19 at depths 9 and 10; these are not timings. Rescaled endpoint aliases passed at the same depth when the reserve was scaled with the controls.
- A separate generic Pascal evaluator now proves the exact constant-control basis sum, scaling, and a finite control min/max certificate at every degree. It agrees exactly with the quadratic and cubic reference evaluators and passes a quartic fixture. It does not yet include all-degree recursive splits, a raw higher-degree evaluator bridge, or an efficient general-purpose evaluator.

Main declarations report propext and/or Quot.sound without Classical.choice or sorryAx. No claim of unrestricted FTC or uniform runtime.

- `RawCubicSignedFTC2035.lean` SHA-256 `686737502f8a2e9ded447a586f845654ecb42a14387401c58f2cbd8cd0b78009`
- `CubicAutoBudget2035.lean` SHA-256 `3d557e7749ea7352f4f09a0d4fa44b46c14ab4f5fc96d95c4eaab0e417e46549`
- `BernsteinGeneric2035.lean` SHA-256 `85eb5dbcdd3a746bbfc48d08a04a3eccdd14c3a34135f4c39db7b4e9561928e8`
- `CubicDepthAudit2035.lean` SHA-256 `f1cd498dd058212c59b389acb1e6e71452d2846d6e233b67912c57642214e8ec`
- `RowSignReflection2035.lean` SHA-256 `7562e51e70c2fffa7861ca3bf29b61613b70f4c05b6c141c10a4349e3a569cbf`
