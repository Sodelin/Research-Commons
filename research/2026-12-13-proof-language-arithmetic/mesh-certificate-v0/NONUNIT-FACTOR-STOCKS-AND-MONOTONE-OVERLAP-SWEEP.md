# Nonunit factor stocks and monotone overlap sweep

- [MasonStockPacking1250.lean](MasonStockPacking1250.lean) combines finite factor receipts with Bézout identities that produce any nonzero scalar, not just 1. The accumulated stock remains nonzero and does not inflate the degree; the result uses actual finite cofactors. The example X and X−2 admits scalar 2 and cannot admit an integer-polynomial combination equal to 1. This accepts cleared rational Bézout data but does not generate them.
- [MasonFiniteFactorDegrees.lean](MasonFiniteFactorDegrees.lean) verifies exact degree sums for finite products and weighted powers, and [MasonRationalStockBridge1250.lean](MasonRationalStockBridge1250.lean) gives the exact equivalence between the rational-root test and an actual nonzero-stock factor receipt.
- [RepresentedRateBudget.lean](RepresentedRateBudget.lean) transports the tiled rational error bound to represented endpoints with the same exact width-proportional rate, assuming both ambient integrals.
- [LedgerOverlapSweep.lean](LedgerOverlapSweep.lean) implements a monotone sweep that advances one cell per step and uses at most the sum of the input cell counts as its recursion budget. It enumerates exactly the actual positive overlap pairs of arbitrary native layouts, including zero-width cells. This is a step bound for enumeration, not a measured wall-clock or bit-cost claim.

Lean 4.19.0 independently replayed 26 named probes. Twenty-three report no axioms; sweep soundness, completeness and their equivalence report only propext and Quot.sound.
