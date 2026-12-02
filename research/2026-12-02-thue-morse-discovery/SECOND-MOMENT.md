# Exact dyadic second moment of matching heights

Use the matching-height function L(v), not the phase agreement length or the progression length. Let B_k = sum_{v<2^k} L(v)^2 for k≥0. The stated ten-coordinate binary transition representation is documented in [the programme hand notes](PROGRAMME-HAND-PROOFS.md), inherited from the [pinned digit recurrence](https://github.com/Sodelin/Work-on-Samuel-Alexander-Research-/blob/19544a4d7608c8cc0d5a1205605c0f38631ca05f/lean/SamuelAlexanderResearch/DigitRecurrence.lean). Under that proved recurrence,

    sum_{k≥0} B_k x^k =
      (1 − 8x + 44x² + 11x³ − 220x⁴ + 220x⁵ − 96x⁶ + 80x⁷ − 56x⁸)
      / [(1−4x)(1−2x)²(1−x)²(1+x)].

Proof. Let S(v) be the inherited 10-vector, with S(2v+d)=M_d S(v). The quadratic features S(v)⊗S(v) propagate by M_d⊗M_d. Thus the dyadic aggregate lives in a single 100-dimensional orbit of A=(M_0⊗M_0)+(M_1⊗M_1), starting at S(0)⊗S(0). Read the L² coordinate. The coefficients of the stated denominator times the series are linear functionals of that same orbit from k=6 onward, since a fixed q=[1,−9,27,−27,−12,36,−16] combines seven consecutive terms. The included exact BigInt checker validates the numerator and 100 consecutive zero residuals at k=9…108. By Cayley–Hamilton for this explicit 100×100 matrix, every subsequent residual vanishes. This finite check certifies an infinite result; it is not statistical fitting. It was executed in Node and exited 0. The recurrence transcribed into the checker is the stated dependency; this new proof is not Lean-checked.

It follows that B_k/4^k tends to 229/32 (evaluate the numerator and the nonsingular denominator factors at 1/4). Thus the mean square over v<2^k grows like (229/32)2^k, even though the first moment grows only linearly in k. That is strong evidence that large heights disproportionately influence the second moment, but no height distribution or quantile is established here. No priority claim.
