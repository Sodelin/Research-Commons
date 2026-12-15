# Exact scale selection at fixed subdivision depth

For each raw rational row (either sign of its nonzero common denominator), strictly ordered rational window and finite depth, compute the smallest Bernstein control among depth-(n) leaves on the compact normalized row. The positive unit-reserve checker on the row scaled by any positive common integer (g) accepts exactly when (g) times that minimum is at least ((2^d)^n), where (d) is the compiler's control degree. No scale works at that depth if the minimum is nonpositive. Otherwise the least valid scale is the ceiling of that threshold divided by the minimum, and the attached ordinary quotient FTC is for the original row. This result does not establish existence of a depth for all nonvanishing rows or cover the negative route in the raw direct-scale compiler.

- [BernsteinHomogeneous2120](BernsteinHomogeneous2120.lean): common scale commutes with compiled controls, sign normalization, trimming, and both child splits.
- [BernsteinLeafMinimum2120](BernsteinLeafMinimum2120.lean): exact finite minimum, scaling law, and least-scale arithmetic.
- [BernsteinLeafScale2120](BernsteinLeafScale2120.lean): early stopping and complete leaf verification are equivalent, with the correct propagated threshold.
- [BernsteinDirectScale2120](BernsteinDirectScale2120.lean): the exact acceptance criterion and original quotient FTC.
- [DyadicLeafAudit2120](DyadicLeafAudit2120.lean): quadratic minima at depths zero through three are (-4,-4,24,304); depth 2 first allows a certificate, least scale 3, while depth 3 allows scale 2.

Lean 4.19 independently replayed the five modules with exit 0. Main declarations use `propext` and `Quot.sound` without `Classical.choice` or `sorryAx`. The audit's minimum computation has no axioms. The exact leaf scan replaces searching over scale factors; it does not promise that scanning all leaves is cheap.
