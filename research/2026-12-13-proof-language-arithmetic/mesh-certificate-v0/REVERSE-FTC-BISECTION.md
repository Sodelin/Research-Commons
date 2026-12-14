# Reverse fundamental theorem: midpoint descent without exact real signs

A six-lane checkpoint in Nolan Downard's derivation-language project; see [the transfer audit](FTC-ARITHMETIC-TRANSFER-AUDIT.md).

[ReverseBisection.lean](ReverseBisection.lean) checks the deterministic midpoint selector on exact cleared data. Choose a half by comparing approximations, not by asking which exact real slope is larger. The chosen half can lose at most the allowed comparison error; with endpoint sample errors bounded by e, the loss in doubled child increment relative to the parent increment is at most four e. Over arbitrary finite depth the declared losses add. Lean also checks the nested dyadic index bounds, and that a cap on the chosen slope at any later stage bounds the original slope up to the accumulated allowance. It separately checks that the two anchored endpoint inequalities add without an extra factor. Exact sample slopes in the path theorem have a common integer scale; the program is not a completed real evaluator.

The file also checks the nonpolynomial rational example: a primitive for the reciprocal square of one plus the input has endpoint values given by the input divided by one plus the input. The finite increment and the two endpoint inequalities follow from the exact cleared product, not from differentiation or a mean value theorem.

Stock Lean 4.19.0 accepted the file, SHA-256 `0ed4f708889f7d096f85e39f3c1a6c7be8bf41f7382ddbf752789fc85e1ff5fc`. The midpoint guard and margin closure print propext and Quot.sound; the index bracket also prints Classical.choice from the proof tactic.

## Companion checks and what remains

- Hand route for real inputs: refine rational endpoint evaluations with errors decreasing proportionally to width times a summable loss. This gives an executable half-selection rule with no exact comparison of real slopes. The nested midpoints supply a Cauchy name. Still to wire into Lean: the supplied real evaluation and the anchored derivative guard at that particular named point, and endpoint continuity for initial localization.
- The width-based tag guard for recovering a primitive sums the left and right anchored errors into exactly one cell-width allowance. For boxed samples, first coalesce repeated tags; this preserves cancellation.
- Rational derivative tests alone are insufficient: a continuous Lipschitz primitive can be locally constant around every rational point and still have positive total change. Endpoint continuity is also necessary in the usual theorem; an isolated endpoint jump is a separate counterexample.
- An alternative hand proof uses a least-upper-bound principle with one-sided derivatives and no upward left jumps. Some real closure principle is substantive: a locally constant step across an unrealized cut has derivative zero on an incomplete ordered field but is not constant.

This is the finite deduction engine and a genuine rational example, not both directions of the full fundamental theorem over the reals.
