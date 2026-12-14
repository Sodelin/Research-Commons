# Show the explicit proof, then allow a checked shorthand

The opt-in production module defines a term shorthand shape_match%(ha,hb,reading) and a tactic alias audited_clock ha hb reading. Each expands to the audited ClockShapeMatch.recover_match theorem, given the two drain receipts and the rule's input reading match. It does not discover a clock, manufacture premise proofs, or search the lemma environment. Use the direct term whenever easier to audit or explain.

The regression checks that the stored elaborated kernel expression is structurally identical in all three presentations: explicit term, production macro, and tactic alias. It also applies the full dependency traversal (including helper bodies) and rejects Nat, Eq and equality transport in these proof objects. The lower layer still uses constructor discrimination, recursion on the observation plan, definitional reduction, propositions and dependent typing. The macro parser/elaborator itself is tooling, not part of the audited proof object.

Replay on stock Lean 4.19.0, success: lake build BinaryFamily.CheckedProduction; lake env lean audit/ProductionGate.lean. This tests one approved production in one pinned environment, not an unqualified global whitelist for any future macro invocation. The same checking policy should run on each exported theorem.
