# Parity cancellation: exact converse in Lean
Using pinned Lean 4.19.0 (6caaee842e94), fresh Lake build exited 0. Universal cancellation of integer-valued mod-2 probes holds exactly when a listed shift is even. Otherwise the parity character has mixed response equal to the same character times (-2) to the list length. The general modulus converse is not checked here. This is discrete algebra, not a statement about scanner geometry.
```
info: proofBridgeLeanCore: no previous manifest, creating one from scratch
info: toolchain not updated; already up-to-date
✔ [2/8] Built Bob.Core
✔ [3/8] Built Bob.Shifts
✔ [4/8] Built Bob.Modular
ℹ [5/8] Built Bob.Composition
info: ././././Bob/Composition.lean:41:0: 'Bob.Composition.foldOps_append' does not depend on any axioms
info: ././././Bob/Composition.lean:42:0: 'Bob.Composition.foldOps_intertwine' does not depend on any axioms
info: ././././Bob/Composition.lean:43:0: 'Bob.Composition.foldOps_perm' depends on axioms: [propext]
info: ././././Bob/Composition.lean:44:0: 'Bob.Composition.modular_cover_grows' depends on axioms: [propext, Quot.sound]
ℹ [6/8] Built Bob.BinaryConverse
info: ././././Bob/BinaryConverse.lean:76:0: 'Bob.BinaryConverse.modTwoCoverIff' depends on axioms: [propext, Quot.sound]
ℹ [7/8] Built Bob
info: ././././Bob.lean:7:0: 'Bob.foldOps_zero_member' depends on axioms: [propext]
info: ././././Bob.lean:8:0: 'Bob.Shifts.mixed_eq_foldOps' does not depend on any axioms
info: ././././Bob.lean:9:0: 'Bob.Modular.bundle_zero' depends on axioms: [propext, Quot.sound]
Build completed successfully.
3bcb02b6f59d53ac1eb0d97befd1687f833bd142b2e99eb5f0d350221da7ed9e  Bob.lean
```
BinaryConverse.lean SHA-256 a05965e1acd47bca8bc134113e69c0049f2c7c9756d59a9dcbcb746d41630c61.
