# All-degree raw coefficient compilation on rational windows

Lean 4.19.0 independently replayed the final files below with exit 0.

- For any finite raw integer polynomial coefficient list and any strictly ordered represented rational endpoints, the affine compiler produces exact Bernstein controls by homogeneous Horner recurrence. Scaling both integer coordinates exactly scales both components by the same power, so the resulting rational read is pointwise equal to the original raw denominator.
- The generic recursive control checker now gives ordinary quotient FTC directly for the original arbitrary-degree denominator on its original rational window, conditional on a successful oriented bound and sufficient reciprocal budget. Negative common stock is covered by exact normalization. This is not a guarantee of successful certification at a particular finite depth. Equal endpoints remain a separate previously checked point case.
- End-to-end Lean execution on the quartic 1+x²+x⁴ over [-1,1] accepted the stated bound even before subdividing, and the original quotient theorem checked for every polynomial numerator. A separate genuine near-miss quartic on [-1/8,1] has independently checked raw affine coefficients and shallow rejection. A deep run of the unmaterialized reference checker did not complete within the small replay budget; this is a performance boundary, not evidence of a root or a failed theorem.
- The supporting fraction-free stock theorem also proves that padding by a trailing zero changes both stored components by exactly the point's common denominator; this does not alter the rational value.

Main statements use propext and/or Quot.sound, not Classical.choice or sorryAx. All-degree here concerns polynomial denominator representation and the stated ordinary quotient FTC, not unrestricted calculus.

- `WindowBernsteinAlias2050.lean` SHA-256 `922e73c31e86f0d8c5adfe22686f3fc34e4a533cd7b9851796b97ef6360b2a92`
- `BernsteinAffineCompile2050.lean` SHA-256 `11615a5c939b39ac04d7012ed1e890a7cb16155c6fa1bde0c386bd0cb9b09c6d`
- `RawStockHomogeneous2050.lean` SHA-256 `2c9ada784f27dd858d4fa9cd68df3044136be832c1ae5fd3070d50a66bf5633c`
- `CompiledBernsteinWindow2050.lean` SHA-256 `50fdf573d3a011599066595d420c3995602c03213b0b179daa17e0969f961199`
- `AffineQuarticRegression2050.lean` SHA-256 `386c1318676832f8dbe37165379b9919d3b666222a007893b2b41dbbd6f2b935`
