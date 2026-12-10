# ProofBridge Lean Core: composition
Pinned Lean 4.19.0 (commit 6caaee842e94). Fresh local `lake build` exited 0. The umbrella now imports Bob.Composition.
Checked: append composes folds, an intertwining map transports the fold, commuting moves can be permuted, and appending shifts preserves existing modular coverage. None checks an analytic or geometric theorem.
```
✔ [4/7] Built Bob.Modular
ℹ [5/7] Built Bob.Composition
info: ././././Bob/Composition.lean:41:0: 'Bob.Composition.foldOps_append' does not depend on any axioms
info: ././././Bob/Composition.lean:42:0: 'Bob.Composition.foldOps_intertwine' does not depend on any axioms
info: ././././Bob/Composition.lean:43:0: 'Bob.Composition.foldOps_perm' depends on axioms: [propext]
info: ././././Bob/Composition.lean:44:0: 'Bob.Composition.modular_cover_grows' depends on axioms: [propext, Quot.sound]
ℹ [6/7] Built Bob
info: ././././Bob.lean:6:0: 'Bob.foldOps_zero_member' depends on axioms: [propext]
info: ././././Bob.lean:7:0: 'Bob.Shifts.mixed_eq_foldOps' does not depend on any axioms
info: ././././Bob.lean:8:0: 'Bob.Modular.bundle_zero' depends on axioms: [propext, Quot.sound]
Build completed successfully.
f8661817b191dabb8d8690948dc101417735104b06bbd2425bbce8e6bd103c1b  Bob/Composition.lean
893b3f79a19d82da86dc70d4f859b297da0a87e326b4a472ac35dcdbb5dc5580  Bob.lean
```
