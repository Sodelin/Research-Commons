# Sparse signed factorizations and affine chain

**2026-12-15 15:15 UTC.** Independent Lean 4.19.0 replay exited 0. 13 named probes have no axiom dependencies; 9 report only `propext`. No choice, quotient soundness, or admissions are reported.

- [Sparse executable report](MasonCompactReport1515.lean): output keeps only positive-degree squarefree factors, with strictly increasing positive original exponents, pairwise Bézout certificates, and coefficientwise exact recombination using the direct [signed-content readout](MasonSignedContentReadout1515.lean). Skipped constants are actually unit rows, so [compaction](MasonSparseBasis1515.lean) preserves the exact product without renumbering. An executable smoke test on the coefficient row of x⁴ returned the single entry `(4,[0,1])`, not exponent one.
- [Independent roster alignment](MasonIndependentRoster1515.lean): a supplied valid indexed basis need not come from the algorithm. Its peeled radicals still match every actual raw stripping layer up to exact nonzero stocks. This is layer agreement, not yet full independent factor uniqueness with optional padding.
- [Affine strict secants](PolynomialAffineSecant.lean) and [diagonal chain](PolynomialAffineDiagonal.lean): zero, negative and positive rational slopes all obey the polynomial affine derivative chain; the composed primitive gives exact represented FTC on arbitrary strict domain endpoints for the pulled-back derivative. The source does not assert constructed transformed represented endpoint objects or unrestricted change of variables.

```text
c101e289a1e029f6e0358631940be7c2e837905cf7f5459413f7a2459b30ac88  MasonSignedContentReadout1515.lean
e93debe44c01a035728aad2e2ee94024f1c2019ecc18d356496512c3bb7dfa13  MasonSparseBasis1515.lean
6f55bc7365f5f708fe276edfd68187f52b5c7ae3d0bc7bac9e7cff0b758c7636  MasonCompactReport1515.lean
8dc705484b1d9dda600af69a470ffa147acfe7cdc820c4923496bcb80ddadac0  MasonIndependentRoster1515.lean
2328d5f6071e7de260e3d889a540aa343373c9b428b18d5ec4753eb3496dae3b  PolynomialAffineSecant.lean
a4333a83ef6c31abab6043bdb12f5ddd5aee680f21103c9a27ba09dee8c3f63a  PolynomialAffineDiagonal.lean
```
