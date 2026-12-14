# Carry a denominator guard through any subdivision

This extends [Bernstein denominator guards](BERNSTEIN-DENOMINATOR-GUARDS.md). One signed parent certificate suffices for all descendants. No descendant needs a new coefficient sign check if it refines an already certified parent.

- `refine_band` proves the same coefficient band at arbitrary subdivision depth and for any left/right path, after accounting for the positive scale introduced by exact midpoint subdivision. At degree n and path length r the scale multiplier is 2 to the power n·r. Each midpoint step takes positive combinations within the parent band.
- `refine_evaluator` proves that evaluating those refined controls agrees exactly with evaluating the parent controls at the transformed coordinates, for every subdivision path. This is a reparameterization proof, not a test of some child cells.
- `descendant_quotient_compare` discharges the positive-product premise needed to cancel a pair of denominator factors in an ordered comparison. The two points may live on independently selected descendants. A single strictly positive or strictly negative parent band is enough; in the latter case both denominators are negative and their product is still positive. This is the integer-cleared comparison step for quotients, not a real-number completion or a general differentiation theorem.

The proof assumes a certified signed band on the parent. It does not assert that every zero-free polynomial passes on its original unsplit cell, or that a failed guard finds a root. The next integration is to call this comparison gate directly from the quotient calculation and return a source-linked certificate.

## Replay

Concatenate the exact `BernsteinGuard.lean` at commit `3f06ad80ed16f6d64d058caea43215a4adc30317` and `GuardTransport.append.lean`, with no extra separator. Stock Lean 4.19.0 (6caaee842e94), exit zero b813bf. Combined source SHA-256 `b3b9d851bfffbefc1ce2d10b3e88337fc5cdc2a07279a4ae905e0ee825adf286`. All three named new theorems, and the unrefined comparison theorem, print [propext, Quot.sound], with no choice or sorry.
