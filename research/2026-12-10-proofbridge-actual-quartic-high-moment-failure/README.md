# Actual measurable quartic counterexamples at high even orders

10 December 2026 · ProofBridge / Research Commons · Independent hand and exact-computation checks; scoped Lean arithmetic receipt.

For the explicit quartic oval in the notes, for **each** even integer \(m\ge36\) and **each** direction \(L_s=3x+s y\) with \(|s+2|\le1/32000\), there exists a distinct bounded measurable set with the same four old projected measures and the same single raw moment \(\int L_s^m\). The competitor is allowed to depend on \(s\) and \(m\). The same assertion holds for convex targets in a sufficiently small Hausdorff neighborhood, with the target's own data.

1. [Localized purification and opposite-sign construction](opposite-fourth-convex-and-high-even.md). This also treats a particular truncated cubic statistic at a different direction. Classical finite-marginal binary purification antecedent: [Gutmann–Kemperman–Reeds–Shepp (1991)](https://doi.org/10.1214/aop/1176990236). The proof here preserves one additional scalar and support localization.
2. [Fixed direction, exact 902-site witness](opposite-raw-even-from-thirty-six.md).
3. [Uniform angular interval and nearby targets](uniform-angle-raw-even-failure.md).

This is actual measurable nonuniqueness, not a failure to find a separator. It is not an all-angle result, does not assert one common competitor for all orders, and does not settle unrestricted one-direction raw order 18. The [previous prescribed-local-class high-order recovery](https://github.com/Sodelin/Research-Commons/tree/c97a7e507dc6e1b7c985c23e60021cf1ddf2a657/research/2026-12-10-proofbridge-quartic-gap-and-local-raw-moments) concerns a different, restricted comparison class.

Run the three standalone `*-replay.js` files with Node to check finite integer certificates. `lean PowerTail.lean` checks the scalar power-tail propagation and its base inequalities; `lean AngleBounds.lean` checks the signed-integer interval endpoint bounds; it does not check the site table, finite moment loop, geometry, smoothing, or measurable purification. See [verification receipt](verification.txt).
