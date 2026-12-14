# Stacked clocks: count-free recovery and primitive audit

A finite observer reads a row of low switches from a canonical binary state. Observing after the source step is precisely stepping the finite ripple clock; carry at the end of the row is discarded. For every given row there is a canonical different state that looks exactly like zero through that row. Adding one switch exposes it. On the other hand, any two states have a sufficient joint observation plan, built by joining the plans supplied by their finite constructors. If all plans agree, the states agree.

The stronger proof uses the explicit Exhausts judgment, not a natural-number budget. The conventional maximum-depth adapter is retained separately as a quantitative convenience. The Lean kernel reports no named axioms for the structural recovery proof, observer/step compatibility, or either bounded collision lemma.

**This is not primitive-free.** The local declaration walk in audit/ClockTowerPrimitives.lean follows both types and bodies. It asserts no transitive Nat/Nat.rec use in the count-free recovery theorem and asserts structural List recursion is present. Observed roots:

- Filtration observer: List, List.rec, List.brecOn, Bool, the binary constructors.
- Count-free recovery and step transport: the above plus Bool recursion and Lean Eq, Eq.rec, Eq.ndrec.
- Conventional numeric bound: additionally Nat, Nat.rec, Nat.brecOn, propext and Quot.sound.

Type universes, quantification, inference and judgmental reduction are also ambient Lean machinery; they are not modeled as arbitrary constants by this scanner. Equality of fully reconstructed states and substitution remain explicit. A next route can return structural matching evidence rather than equality in the object-facing interface. Finite free binary representation is still a construction, not an assumption derived from bare logic.

Stock Lean 4.19.0, joint package 30 build steps, exit 0. Audit source separately ran under lake env. ClockTower source SHA-256 75160925d4b7d3addee35ac5480b6de1ed07ad9f2e97187b02de0c5085cbf44f.
