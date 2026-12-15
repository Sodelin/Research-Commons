# Two ways infinite tag edits can preserve an ordinary cut

Deductive foundations project, Sodelin. Continues `c7528fff106a6fb4d5d92cfd22fb6d1f43a38918`.

- **Small widths.** `OrdinaryFootprint.exact_criterion`: allow zero at every rational tag and optionally one at tags in any given set. On a positive rational window the corresponding ordinary cut exists exactly when the total width charged to marked cells vanishes uniformly over all sufficiently fine tagged meshes. No cardinality assumption. `FootprintUnion.partition` splits a union's footprint into exact component charges; `union` shows two vanishing-width sets have a vanishing-width union.
- **Small heights.** `VanishingTagEdits.countable` gives an independent sufficient rule: add readings at any sequence of included rational tags, even with dense positions or repeats. The baseline respects aliases, and uniformly late additions must be arbitrarily close to some baseline value at their own site. Finite heads are handled by bounded tag edits and the tail by a whole-mesh perturbation. The original ordinary cut is retained. This does not remove arbitrary readings or cover an arbitrary bounded infinite perturbation.
- **Transfer.** `MovingApproximation.characterize` isolates an exact certificate interface for supplied families: choose a different cut-equivalent comparison family at each precision. Uniformly late target readings must be close to arbitrarily late comparison readings. No selector or common approximating family is needed.
- **Arithmetic.** `SpikeLadderReceipts.validate` checks the first winning budget using just the proposed flag and its predecessor (only the proposed flag at zero). `SpikeLadderBinary.binary_correct` independently checks a dividing search on a bounded monotone Boolean sequence with a winning endpoint. The combined crop-specific wrapper was not verified and no oracle for arbitrary cut comparisons is claimed.

## Independent Lean replay
Exact source hashes and axiom probes, exit 0:

```text
Lean (version 4.19.0, x86_64-unknown-linux-gnu, commit 6caaee842e94, Release)
8336b33bac5de23abed2c8072662898e2273db6a2820c622cf437d6bebccd0a0  MovingApproximation.lean
'MovingApproximation.characterize' does not depend on any axioms
'MovingApproximation.agreement' does not depend on any axioms
'MovingApproximation.cuts' does not depend on any axioms
13a47b23f55c66df363c5d2a94bac4d98a06391b843bd83ba2952fb4a21ba794  OrdinaryFootprint.lean
'OrdinaryFootprint.footprints' does not depend on any axioms
'OrdinaryFootprint.exact_criterion' does not depend on any axioms
a8a917c8791b71998d60c7de8abe9c922894c1f740f7a73cfa43074432fac580  FootprintUnion.lean
'_private.FootprintUnion.0.FootprintUnion.area_zero' does not depend on any axioms
'_private.FootprintUnion.0.FootprintUnion.add_zero' does not depend on any axioms
'_private.FootprintUnion.0.FootprintUnion.alternate' does not depend on any axioms
'FootprintUnion.partition' does not depend on any axioms
'FootprintUnion.union' does not depend on any axioms
0597a59e6eb4bfa0fafdee03c9346a8e0c819af2cfc8e54cb504cddfa1c2d7d0  VanishingTagEdits.lean
'VanishingTagEdits.alter' does not depend on any axioms
'VanishingTagEdits.transport' does not depend on any axioms
'VanishingTagEdits.same_cut_agree' does not depend on any axioms
'VanishingTagEdits.limit' does not depend on any axioms
'VanishingTagEdits.augment_one' does not depend on any axioms
'VanishingTagEdits.finite_head' does not depend on any axioms
'VanishingTagEdits.countable' does not depend on any axioms
c5797b479720864290b4857a74e6502837d0e9b9cbe6cf09d984377cbf4f4615  SpikeLadderReceipts.lean
'Spike.Stack.Twin.Secant.Strip.Survey.Scatter.Transform.Lattice.Stairs.PeakLadder.Segment.reads_exact' does not depend on any axioms
'Spike.Stack.Twin.Secant.Strip.Survey.Scatter.Transform.Lattice.Stairs.PeakLadder.Segment.validate' does not depend on any axioms
b3702cd2eccedc783d9efcd814c1512eacc0f580062676dca0f7a318173022ae  SpikeLadderBinary.lean
'Spike.Stack.Twin.Secant.Strip.Survey.Scatter.Transform.Lattice.Stairs.PeakLadder.Segment.split_sum' does not depend on any axioms
'Spike.Stack.Twin.Secant.Strip.Survey.Scatter.Transform.Lattice.Stairs.PeakLadder.Segment.binary_correct' does not depend on any axioms
```
