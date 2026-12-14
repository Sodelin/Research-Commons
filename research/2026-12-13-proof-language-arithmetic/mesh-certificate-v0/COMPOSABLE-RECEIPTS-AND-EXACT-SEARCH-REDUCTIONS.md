# Composable receipts and exact search reductions

**Integral receipts.** [SpikeCompose](SpikeCompose.lean) composes finite-subsum exceptional-source receipts in series using added budgets and explicit compatible error levels. [SpikeConcord](SpikeConcord.lean) proves two-way receipt equivalence and congruence under pointwise addition, preserving the signed strict integral cuts from one supplied Cauchy baseline sum. The sum's tag domain is an intersection. The theorem is not a claim that separate integrability alone supplies common tags or unconditional integral linearity.

**Geometry.** [TurnPack](TurnPack.lean) constructs the exact predecessor lookup from four certified ordered angular blocks and keeps same-effort cover/witness correctness. For N sites and balanced blocks of height at most h, it uses at most 4hN determinant threshold probes plus at most 4hN dot-sign tests, with capacity 2^h−1 per block. The cost of preparing or validating sorted input is not included. The extra coordinate comparisons are outside the earlier Boolean-only oracle lower bound.

**Arithmetic.** [PowerCompact](PowerCompact.lean) removes dead positions and constant queries without changing the exact solvability question for repeated physical thresholds at any depth and arbitrary remaining lie credits. Surviving order and credits suffice. The recursive solver trims each child and tries only proper cuts. No wall-time bound is asserted.

[Independent Lean 4.19 replay](COMPOSABLE-RECEIPTS-AND-EXACT-SEARCH-REDUCTIONS-RECEIPT.txt): 59 named probes, none reporting axioms.
