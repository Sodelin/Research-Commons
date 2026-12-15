# Exact signed-height criterion for optional rational tags

Deductive foundations project, Sodelin. Continues `c3f8b8093ba0b9fc9655fbf98cf136a40627cc44`.

**Main result: `SignedHeightCriterion.iff_tails`.** On a strict rational window, assume zero is available at every tag. Ordinary tagged integrability is then equivalent to a uniform two-sided bound on its available values together with vanishing marked widths for both fixed-height superlevel tests at every positive rational height. The positive test allows a value at least the height; the negative test allows a value at most its negative. The cut, if it exists, is exactly zero. The result needs no minimum nonzero height, no finite or countable site roster, and no cancellation hypothesis. This is a criterion for graphs with optional zero, not all ordinary functions or a countable additivity theorem.

- `OptionalReadout.zero_cut` identifies the cut from a late exact anchor. `restrict_options` removes readings while keeping zero without changing the cut.
- `SignedOptionalDecomposition.exact` splits convergence into the nonnegative and nonpositive branches. A reading of the original is repriced on the same shape using zero for the unselected sign.
- `OrdinaryHeightCriterion.characterization` obtains nonnegative sufficiency by valuing small readings against the whole width and larger readings against a uniformly vanishing footprint. `OrdinarySignedFootprint.both_tails` obtains necessity by reflecting the negative side, using only the ability to choose zero.

**Arithmetic:** `SpikeLadderExponential.exponentialBudget` finds the first strict winning budget by a dyadic probe sequence and then binary search. No caller-supplied horizon or precomputed table is required. An exact per-query comparator and its soundness are still required; this does not construct a comparator for arbitrary represented cuts.

## Independent replay

```text
Lean (version 4.19.0, x86_64-unknown-linux-gnu, commit 6caaee842e94, Release)
314d4bbffb89cd3f46cc571024e37fb975b33a3a8d797142bf49e0ac86935a9e  OptionalReadout.lean
'OptionalReadout.restrict_options' does not depend on any axioms
'OptionalReadout.characterization' does not depend on any axioms
'OptionalReadout.ordinary_anchor' does not depend on any axioms
'OptionalReadout.zero_cut' does not depend on any axioms
ab9d160d006c9a135c86a5939019568c7896daceb8dbdc81b9dbcad526e148a0  SignedOptionalDecomposition.lean
'SignedOptionalDecomposition.split' does not depend on any axioms
'SignedOptionalDecomposition.exact' does not depend on any axioms
7ac767495864dd4e2893a9278b7f73af175c4bd2ede179d320dd61c6c463b847  OrdinaryHeightCriterion.lean
'OrdinaryHeightCriterion.budget' does not depend on any axioms
'OrdinaryHeightCriterion.no_positive_mass' does not depend on any axioms
'OrdinaryHeightCriterion.exact' does not depend on any axioms
'OrdinaryHeightCriterion.characterization' does not depend on any axioms
0dd0a0ac63d1fd8a25408d388aef95c98507c56a9ebaf70f6ebd2ec386a28949  OrdinarySignedFootprint.lean
'OrdinarySignedFootprint.reflect_sum' does not depend on any axioms
'OrdinarySignedFootprint.reflect_cauchy' does not depend on any axioms
'OrdinarySignedFootprint.low_high' does not depend on any axioms
'OrdinarySignedFootprint.footprint_mono' does not depend on any axioms
'OrdinarySignedFootprint.low_vanishes' does not depend on any axioms
'OrdinarySignedFootprint.both_tails' does not depend on any axioms
11a8963cc3931b0aadf5936d71bcc55fa4fb8f2e5a5b19ac660297390c9aed69  SignedHeightCriterion.lean
'SignedHeightCriterion.iff_tails' does not depend on any axioms
f52319ef4bee12cc739f7f9949fe7b8c58d4be9e79028f17a7c01ce39e12bf7a  SpikeLadderExponential.lean
'Spike.Stack.Twin.Secant.Strip.Survey.Scatter.Transform.Lattice.Stairs.PeakLadder.Segment.sparse_cofinal' does not depend on any axioms
'Spike.Stack.Twin.Secant.Strip.Survey.Scatter.Transform.Lattice.Stairs.PeakLadder.Segment.bracket' does not depend on any axioms
'Spike.Stack.Twin.Secant.Strip.Survey.Scatter.Transform.Lattice.Stairs.PeakLadder.Segment.finish' does not depend on any axioms
'Spike.Stack.Twin.Secant.Strip.Survey.Scatter.Transform.Lattice.Stairs.PeakLadder.Segment.exponentialBudget' does not depend on any axioms
'Spike.Stack.Twin.Secant.Strip.Survey.Scatter.Transform.Lattice.Stairs.PeakLadder.Segment.exponential_zero' does not depend on any axioms
```
