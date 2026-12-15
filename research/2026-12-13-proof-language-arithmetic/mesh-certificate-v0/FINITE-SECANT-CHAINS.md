# Join local calculus across arbitrary finite rational seams

Deductive foundations project, Sodelin. Checkpoint based on `a207600e367ad63d34e1f70f2fbeed274756e9e5`.

**Main result: `FiniteSecantChain.both`.** Any nonempty finite chain of adjacent rational windows supplies the canonical packet and both FTC directions on a strictly ordered ambient interval, including represented subintervals that cross seams. The same rational-readout primitive and slope field are used throughout; both respect rational equivalence. On each closed piece we require a value modulus for each and local near-diagonal secant convergence. There is no additional cross-seam estimate, global modulus or fixed bound on the number of seams. The positive-width cross secant lies between the two local secants because widths are nonnegative and increments telescope; equal-endpoint cases use the canonical diagonal. The chain proof uses finite structural induction.

**Boundary:** `CanonicalKinkObstruction.no_modulus` shows that matching seam values alone does not suffice. For the positive-part function, left and right slopes remain zero and one at arbitrarily small widths, whatever diagonal value is supplied. This rules out the stronger global canonical secant modulus, not ordinary integrability of the kink.

**Independent exact arithmetic:** `SpikeLadderGlobalPrice.Segment.signed_advantage` (in the module's full PeakLadder namespace) unifies the growing and saturated regimes. On each represented crop, the keep-minus-skip score is twice the smaller of retained mass and the sum of the first two inward readings, less twice the next relevant shell bonus. It does not assume a constant ratio.

**Verification:** Clean local replay with Lean 4.19.0. Nineteen declaration probes; no new axiom declarations or proof placeholders. The finite calculus and capped-score statements have no reported axioms. Three statements in the kink obstruction use only `propext`. The result does not cover infinite partitions, unrepresented endpoints, arbitrary discontinuities or RH.

```text
Lean (version 4.19.0, x86_64-unknown-linux-gnu, commit 6caaee842e94, Release)
59bda382e886ea3c4f60a91c4f3f627d840889caf3be0cd910efe30fb9fd8999  PiecewiseValueMod0710.lean
'PiecewiseValueMod0710.glue' does not depend on any axioms
'PiecewiseValueMod0710.finite_glue' does not depend on any axioms
30a3e8d9a84324a04c5066259724a0bf126a7103264d15d8c0b0e4f7558dfcfa  SeamSecant.lean
'SeamSecant.sandwich' does not depend on any axioms
'SeamSecant.stitched' does not depend on any axioms
'SeamSecant.cross_near' does not depend on any axioms
'SeamSecant.local_glue' does not depend on any axioms
'SeamSecant.value_glue' does not depend on any axioms
'SeamSecant.glue' does not depend on any axioms
5bc0150edd8fa30c23c4c960d51a9f15982e20ba1cff95b45a438c470f2f6c33  FiniteSecantChain.lean
'FiniteSecantChain.admit' does not depend on any axioms
'FiniteSecantChain.packet' does not depend on any axioms
'FiniteSecantChain.both' does not depend on any axioms
475720235b0f09ffcc000db0474247f2c0b1fc51c77ee410d7ef18adbb261783  CanonicalKinkObstruction.lean
'CanonicalKinkObstruction.seam_value' does not depend on any axioms
'CanonicalKinkObstruction.left_exact' depends on axioms: [propext]
'CanonicalKinkObstruction.right_exact' depends on axioms: [propext]
'CanonicalKinkObstruction.no_modulus' depends on axioms: [propext]
6e7c8d61299e1d718257783388de08601031bd3d06a6953507e349d23df0cf6c  SpikeLadderGlobalPrice.lean
'Spike.Stack.Twin.Secant.Strip.Survey.Scatter.Transform.Lattice.Stairs.PeakLadder.Segment.low_crossing' does not depend on any axioms
'Spike.Stack.Twin.Secant.Strip.Survey.Scatter.Transform.Lattice.Stairs.PeakLadder.Segment.capped_low' does not depend on any axioms
'Spike.Stack.Twin.Secant.Strip.Survey.Scatter.Transform.Lattice.Stairs.PeakLadder.Segment.two_score_balance' does not depend on any axioms
'Spike.Stack.Twin.Secant.Strip.Survey.Scatter.Transform.Lattice.Stairs.PeakLadder.Segment.signed_advantage' does not depend on any axioms
```
