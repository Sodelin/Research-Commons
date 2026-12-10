# ProofBridge Lean Core
A small dependency-free Lean 4.19.0 package for reusing exact proof parts. Run `lake build` with the pinned toolchain. This is a separate package and does not change existing Research Commons imports.

* `Bob.Core`: generic operator folds, invariant preservation, and the rule that one annihilating operator zeroes a fold when it commutes with the others and they preserve zero.
* `Bob.Shifts`: integer finite differences instantiate the shared operator rule instead of proving the list argument again.
* `Bob.Modular`: a collection of modular probes can each be canceled by a different member of the same shift list. For example, the list with shifts 6 and 10 covers probes modulo 3 and 5 without requiring either shift to be a multiple of both moduli. The theorem is about operator outputs, not which residues are represented in a signal.

Manual-to-Lean boundary: these modules check discrete identities and implications. They do not establish the fan-beam analysis, a Gardner uniqueness result, the twin-prime bound, or formalize the full archive. Those need separate model lemmas or analysis before they can import the shared argument.

## Verification
Lean 4.19.0, commit 6caaee842e94; Lake build exited 0. No additional dependencies. Main checked declarations reported by Lean:
```
✔ [4/6] Built Bob.Modular
ℹ [5/6] Built Bob
info: ././././Bob.lean:5:0: 'Bob.foldOps_zero_member' depends on axioms: [propext]
info: ././././Bob.lean:6:0: 'Bob.Shifts.mixed_eq_foldOps' does not depend on any axioms
info: ././././Bob.lean:7:0: 'Bob.Modular.bundle_zero' depends on axioms: [propext, Quot.sound]
Build completed successfully.
0e550f33b25193081e965d39d38e4ea903cc3c631a20285dbf7459d6eacf8eb8  Bob.lean
e7581f2bfba6e4056955663aab2c1eb475f1b43d1ce11c4ee2f0fbdf3c463f82  Bob/Core.lean
97821913da32b3321da24d8f8ff1b562ac2b8903e010312d3a1929422b4e1bf8  Bob/Modular.lean
c9804e2670d3aff36cab3e5b3875eacd158cd7b20f1276d27bfc1946f0ebe413  Bob/Shifts.lean
45f900cd12127c2597336c0df04f64958d24bb589d1a6c18c39eee1e70c1a8f2  lakefile.lean
55e97be96000b5e9e290c9e74482e5e317861499a5540353ce845471bded8cea  lean-toolchain
```
