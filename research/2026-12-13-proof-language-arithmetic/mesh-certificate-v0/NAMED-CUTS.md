# Named cuts, without a boundary matcher

The [earlier local-receipt checker](RECEIPT-BOUNDARY.md) verifies a proposed finite boundary by searching for canceling observation pairs. This alternative has **no boundary matcher or search** in its rule interface or implementation. The proof author supplies the wiring by naming the occurrences to cancel. The kernel checks the resulting proof term.

A receipt carries input and output lists of observed samples, one proposed arithmetic contribution, and a lower and upper residual. There is no global function parameter, and two samples with equal labels can have different values.

- **Atom.** One local equality or signed band attaches a proposed contribution to its two endpoint samples. The theorem directly introduces that receipt, without any printed axioms.
- **Join.** Put two receipts side by side. Their boundaries concatenate and their contributions and residual bands add.
- **Cut.** Remove the exact same named sample from opposite sides. Prefixes and suffixes are explicit, so the cut need not be at either end. More generally `cutTape` cancels a whole listed block that is explicitly the same on both sides. The scalar contribution and signed band do not change.
- **Derived chaining.** Join two receipts and cut the declared common middle tape. Neither a separate path traversal nor a chain axiom is required. Single-sample cut is derived from tape cut; a zero wire is an atom, and reversal follows from the residual inequalities.

`receipt_join(...)` and `receipt_cut(...)` are small exact Lean term tactics: they just expand to named rule applications, without scanning arrays, running a boundary matcher, or deciding which label to pair. There is a runnable example joining three receipts in scrambled order and then performing exactly two named cuts. The two cuts have the same label but different payloads; the file checks they are different sample terms. The underlying append-and-sum law still uses structural induction once in the arithmetic layer. No induction over a calculus path and no separate rule interpreter are used in the example. This is not a claim that Lean's entire substrate is induction-free, or that an explicit wiring plan is always available from local data alone.

## Native verification

Replay `NamedCut.lean` standalone with stock Lean 4.19.0, commit 6caaee842e94. Exit zero, receipt 8a7ce9; source SHA-256 `c68f45185dcdae76c8c3acb382388e4ded4b1535889f3b4e5d3cdf7357779901`. Explicit replay, join and cut report [propext, Quot.sound], without Classical.choice or sorry; the atom rule prints no axioms. Next construct the named-cut inputs directly from the guarded quotient arithmetic and separately justify when the real-name layer supplies the needed connections.
