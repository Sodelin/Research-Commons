# List-free conservation and memoryless switches

The [earlier phase clock](../FirstPrinciplesClock.lean) already had a transition on the current quotient-and-phase pair rather than a list of previous ticks. Its proof for arbitrary walk lengths still used induction. The [earlier six-law audit](../SIX-LAWS.md) also separated agreement now from agreement under permitted continuations. This packet extends those ideas to the signed receipt layer, rather than claiming that list-free states are new.

## Conservation before enumeration

The new arithmetic judgment needs only net change, a predicted change, and a signed residual band. Joining two bands adds them. Re-expressing a boundary is valid when its net observation agrees with the old one. Cutting a named balance is a corollary of this transport: adding the same value to both endpoints did not change the net. There is no list, structural traversal, or matcher in this core. A boundary adapter can supply **any** representation and the single law that combining two boundaries adds their observations. The earlier named-observation layer remains useful if the physical identity of a sample, not only its numeric value, has to be checked. The source includes a second representation by two integer columns and a signed-scaling rule that reverses the residual endpoints on a negative multiplier.

## A switch that forgets history without losing the proof

- Pick a visible state and an explicit canonical representative for it. Reset discards all other detail by going to that representative. It preserves the current visible reading and applying it twice is the same as applying it once.
- A deterministic move can run on the smaller state exactly when **equal visible inputs always give equal visible outputs**. This condition constructs the smaller move and proves its uniqueness. Two lowered switches compose correctly without storing or traversing a history. With a relation instead of a deterministic move, require the same possible visible outcomes; refusal can be included in the outcome type.
- Equal readings today do not suffice. The included switch reads the hidden bit on its next step, so erasing that bit is unsound for that switch. A reset which merges distinct raw states cannot also be universally undone.
- The arithmetic example carries just the current balance and signed error bounds. Adding one local checked piece preserves that invariant. Two such additive updates commute, with no stored path. This does not assert that arbitrary state-dependent switches commute, or that the fixed set of summary fields suffices for every problem.

These are one-step and composition laws with no list induction in their proofs. A separate theorem that generates every possible length of orbit, or gives every analytic point the required certificate, may still need induction or an independently proved existence/reachability principle. The result is a list-free certificate core, not a proof of calculus from no assumptions.

## Native replay

Standalone `MemorylessSwitch.lean` includes the conservation core and the new switch rules. Stock Lean 4.19.0 (6caaee842e94), exit zero c1eba9; SHA-256 `2cb08140224e0238932e7d96b2478f144aa755e608c2a56004245db571ed967b`. Reset stability, deterministic descent/composition, and impossibility of undoing a collision print no axioms; relational descent prints only propext; the signed arithmetic receipts print [propext, Quot.sound]. No sorry or Classical.choice.
