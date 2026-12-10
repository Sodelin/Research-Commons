# Evidence and identifiability
ProofBridge Lean Core / Dec. 10, 2026. This module is deliberately model-agnostic. Given an allowed-world predicate, readings, and a target claim, a fit is an allowed world with the observed readings. Identification means that every two allowed worlds with equal readings agree on the target. Identification can therefore hold for a specific property without recovering the entire world, and a claim can fail identification without proving its negation.

Kernel-checked statements cover a matching pair that defeats identification, a criterion for an extra observation that separates every relevant competing pair, and the fact that appending a report entirely determined by existing readings cannot resolve an ambiguity. A finite deterministic transcript lemma gives the induction used in adaptive scanner lower bounds; it requires a closed baseline path and equal responses on it, not real scanner geometry. The two-cell-switch witness uses 2×2 diagonal and off-diagonal binary grids: row and column sums agree, diagonal count differs, and directly observing that count separates this pair.

This offers a framing for evidence review: a timeline consistent with a record is not necessarily forced by the record. A second summary computed from the same underlying readings alone adds no identifying information to those readings; an independently authenticated event could distinguish timelines, depending on the model. No evidence from an actual case, legal finding, probabilistic assumption, or complete continuum tomography proof is claimed.

## Verification
Lean 4.19.0 (6caaee842e94); Lake build exit 0. No sorryAx.
```
ℹ [5/9] Replayed Bob.Composition
info: ././././Bob/Composition.lean:41:0: 'Bob.Composition.foldOps_append' does not depend on any axioms
info: ././././Bob/Composition.lean:42:0: 'Bob.Composition.foldOps_intertwine' does not depend on any axioms
info: ././././Bob/Composition.lean:43:0: 'Bob.Composition.foldOps_perm' depends on axioms: [propext]
info: ././././Bob/Composition.lean:44:0: 'Bob.Composition.modular_cover_grows' depends on axioms: [propext, Quot.sound]
ℹ [6/9] Replayed Bob.BinaryConverse
info: ././././Bob/BinaryConverse.lean:76:0: 'Bob.BinaryConverse.modTwoCoverIff' depends on axioms: [propext, Quot.sound]
ℹ [7/9] Built Bob.Evidence
info: ././././Bob/Evidence.lean:100:0: 'Bob.Evidence.add_derived_iff' does not depend on any axioms
info: ././././Bob/Evidence.lean:101:0: 'Bob.Evidence.enough_extra_data' depends on axioms: [propext, Classical.choice, Quot.sound]
info: ././././Bob/Evidence.lean:102:0: 'Bob.Evidence.same_on_path' does not depend on any axioms
info: ././././Bob/Evidence.lean:103:0: 'Bob.Evidence.two_view_does_not_identify' depends on axioms: [propext]
ℹ [8/9] Built Bob
info: ././././Bob.lean:8:0: 'Bob.foldOps_zero_member' depends on axioms: [propext]
info: ././././Bob.lean:9:0: 'Bob.Shifts.mixed_eq_foldOps' does not depend on any axioms
info: ././././Bob.lean:10:0: 'Bob.Modular.bundle_zero' depends on axioms: [propext, Quot.sound]
Build completed successfully.
876729d9b15f51229a8c9dd8544d828f1dbc5df18d845ecd65d512b617ab07f2  Bob/Evidence.lean
6a055a9ebae484631faa28886714f738d9dc9432dcfc250052af0c1385ea3ab8  Bob.lean
```
