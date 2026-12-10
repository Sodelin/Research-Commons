# Exact universal cancellation modulo 3
Pinned Lean 4.19.0 (6caaee842e94), fresh Lake build exited 0. For modulo 3, every integer-valued probe is canceled exactly when the shift list contains a multiple of 3. Otherwise the integer triple (1,-1,0) is an explicit surviving probe; nonzero mean-zero triples remain nonzero after a cyclic difference by either 1 or 2. This checks modulo 3 only, not general moduli. No sorryAx.
```
info: proofBridgeLeanCore: no previous manifest, creating one from scratch
info: toolchain not updated; already up-to-date
✔ [2/10] Built Bob.Core
ℹ [3/10] Built Bob.Evidence
info: ././././Bob/Evidence.lean:100:0: 'Bob.Evidence.add_derived_iff' does not depend on any axioms
info: ././././Bob/Evidence.lean:101:0: 'Bob.Evidence.enough_extra_data' depends on axioms: [propext, Classical.choice, Quot.sound]
info: ././././Bob/Evidence.lean:102:0: 'Bob.Evidence.same_on_path' does not depend on any axioms
info: ././././Bob/Evidence.lean:103:0: 'Bob.Evidence.two_view_does_not_identify' depends on axioms: [propext]
✔ [4/10] Built Bob.Shifts
✔ [5/10] Built Bob.Modular
ℹ [6/10] Built Bob.Composition
info: ././././Bob/Composition.lean:41:0: 'Bob.Composition.foldOps_append' does not depend on any axioms
info: ././././Bob/Composition.lean:42:0: 'Bob.Composition.foldOps_intertwine' does not depend on any axioms
info: ././././Bob/Composition.lean:43:0: 'Bob.Composition.foldOps_perm' depends on axioms: [propext]
info: ././././Bob/Composition.lean:44:0: 'Bob.Composition.modular_cover_grows' depends on axioms: [propext, Quot.sound]
ℹ [7/10] Built Bob.BinaryConverse
info: ././././Bob/BinaryConverse.lean:76:0: 'Bob.BinaryConverse.modTwoCoverIff' depends on axioms: [propext, Quot.sound]
ℹ [8/10] Built Bob.TernaryConverse
info: ././././Bob/TernaryConverse.lean:83:0: 'Bob.TernaryConverse.modThreeCoverIff' depends on axioms: [propext, Classical.choice, Quot.sound]
ℹ [9/10] Built Bob
info: ././././Bob.lean:9:0: 'Bob.foldOps_zero_member' depends on axioms: [propext]
info: ././././Bob.lean:10:0: 'Bob.Shifts.mixed_eq_foldOps' does not depend on any axioms
info: ././././Bob.lean:11:0: 'Bob.Modular.bundle_zero' depends on axioms: [propext, Quot.sound]
Build completed successfully.
a9ee26e6868d39581e8b408b1e670bb66d5061b6a6b7cf2154a1c320a3caa63a  Bob.lean
```
Source SHA-256 083c6a2884df206b24d29692738bc451f1dadcf255852a672953ab4b3587b955.
