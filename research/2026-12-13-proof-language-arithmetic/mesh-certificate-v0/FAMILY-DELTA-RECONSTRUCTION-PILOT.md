# Family rule deltas: reconstruction and replay

An explicit child names a parent, retains a declared subset of its primitive rules, and supplies a local rule schema on the same judgment carrier. Retained rules are referenced rather than copied. For any receiving language and translation, exact one-way replay of every child derivation is equivalent to replaying every retained parent rule and every newly added rule under its translated premises. This delegates proof verification to the definitions already present in RuleReplay0731. It does not assert unique minimal deltas, automatic discovery of them, or preservation of arbitrary Lean syntax.

Restricting parent rules gives a one-way embedding into the less restricted child. A finite fixture then verifies an added rule can derive a conclusion using a retained parent rule, but withdrawing the prerequisite prevents that conclusion from being replayed unchanged. The proof of absence is explicit, not a failed tactic. Audited replay_iff_delta uses propext; narrower_child_lifts and cannotReuseUnchanged report no axioms.

This is a first scoped construction in Lean 4.19.0. Multiple parents, a serialized format, safe replacement of elaboration rules, a full arithmetic-derived-child acceptance fixture, and discovery of unnamed cross-domain families are not implemented. This is incremental integration after the earlier cold snapshot; no repository migration.
```
8a15b5a87e645c85a7d34934ed73671cf20bc00fffdd7b0d67bc67ec291677c2  FamilyRuleDelta0802.lean
8f167cdaec7564f163161bb2fd234adabe712dfd6da5bbbf989207bcb204ec1e  FamilyRuleDeltaFlatIntegration0802.lean
```
