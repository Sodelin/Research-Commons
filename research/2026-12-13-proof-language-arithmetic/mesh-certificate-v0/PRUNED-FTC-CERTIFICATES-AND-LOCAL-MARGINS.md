# Pruned quotient certificates and local margin evidence

The unscaled runner can now skip subtrees whose proven lower bound cannot improve an already witnessed minimum. The new runner returns the **same output** as the previous unscaled runner for every row, rational window, and depth. A separate exact threshold checker rejects early when an endpoint misses and accepts early when the node floor suffices. These results do not give a better worst-case bound; leaf enumeration is still possible.

A supplied finite rational cover yields a uniform reciprocal budget by taking the maximum of local budgets, not their sum. Compatible local signs do not have to be supplied: the guarded row's finite continuity mesh derives a single global sign without increasing the budget. On the existing Cauchy-named completion, a specified uniform separation from zero transfers to the rational procedure, and the associated restricted magnitude statement transfers back. No claim is made that pointwise nonvanishing on completed points alone yields a uniform witness.

The original rational row for (2x²−1)² receives no certificate at **any** depth despite being strictly positive at every rational point of [0,1]. The actual raw row and both runners were checked against the exact Pell witnesses from the previous checkpoint. This is a failure of the implication from rational pointwise positivity, not an implementation gap.

- [Pruned exact minimum with incumbent propagation](BernsteinPrunedMinimum2140.lean)
- [Endpoint rejection](BernsteinEndpointPrune2140.lean) and [exact bidirectional threshold pruning](BernsteinExactPrunedGate2140.lean)
- [Drop-in unscaled runner](BernsteinPrunedRawFTC2140.lean)
- [Finite covers and completed named separation](BernsteinLocalMargin2140.lean)
- [Raw Pell obstruction](BernsteinPellRunner2140.lean)

Lean 4.19 root replay: six modules exit 0. Main declarations use propext and Quot.sound without Classical.choice or sorryAx.
