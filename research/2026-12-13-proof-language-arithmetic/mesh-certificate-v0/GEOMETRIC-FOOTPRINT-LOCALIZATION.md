# Geometric localization and the range of positive tag heights

Deductive foundations project, Sodelin. Builds on `24b20ea59314bf3702ef9b8bf8e048f92021d726`.

- **Explicit infinite example.** `OrdinaryStripCover.cover` controls the marked widths by the combined widths of a suitable finite rational strip cover and positive mesh guards. `convergent` certifies a finite head and one shrinking neighborhood about a rational accumulation point. `reciprocal_cut` permits optional unit spikes at all positive reciprocal-integer sites; fixed height does not itself obstruct the integral.
- **Quantified geometry.** `FootprintIdeal.localized` needs a vanishing head and a tail bounded only at the currently requested output accuracy. The split may change with accuracy. No separate global tail limit is assumed.
- **A positive band of variable heights.** `OrdinarySuperlevel.superlevel_vanishes` shows that, when every tag also allows zero and ordinary sums converge, every fixed positive superlevel set has vanishing footprint. `BoundedFootprint.integral` gives the reverse direction for a bounded nonnegative graph whose nonzero values are restricted to a vanishing set. `FootprintHeightBand.exact` combines these: when every marked tag can attain one common positive lower height and all values have an upper cap, the ordinary cut exists exactly when the footprint vanishes. This does not settle arbitrary signed edits or let the common lower height vanish when invoking this equivalence.
- **Arithmetic.** The verified crop wrapper returns the first strict winning budget, and the award certifies the optimal keep pattern. `comparisons` bounds oracle calls by the depth h when the initial width is at most two to the h minus one; it does not count arithmetic runtime or constructing the exact proof-carrying oracle.

## Independent Lean replay

```text
Lean (version 4.19.0, x86_64-unknown-linux-gnu, commit 6caaee842e94, Release)
8368b83078279af1ec8f56ad3c6be6466dfa12542a7813c78095b16dc87df23c  FootprintIdeal.lean
'FootprintIdeal.map' does not depend on any axioms
'FootprintIdeal.subset' does not depend on any axioms
'FootprintIdeal.head_tail' does not depend on any axioms
'FootprintIdeal.localized' does not depend on any axioms
9e24206327a7af5ce4b1a6123b7145fb7fd31bc0f3d6c5ff606c8f52df980d3a  OrdinaryStripCover.lean
'OrdinaryStripCover.localized' does not depend on any axioms
'OrdinaryStripCover.bound' does not depend on any axioms
'OrdinaryStripCover.cover' does not depend on any axioms
'OrdinaryStripCover.band_guards' does not depend on any axioms
'OrdinaryStripCover.sum_support' does not depend on any axioms
'OrdinaryStripCover.union' does not depend on any axioms
'OrdinaryStripCover.singleton_band' does not depend on any axioms
'OrdinaryStripCover.singleton' does not depend on any axioms
'OrdinaryStripCover.head' does not depend on any axioms
'OrdinaryStripCover.convergent' does not depend on any axioms
'OrdinaryStripCover.reciprocal_converges' does not depend on any axioms
'OrdinaryStripCover.reciprocal_cut' does not depend on any axioms
5fd37eb3d9de910423f113d04d75c6ac5359bedaddadc22e702bc9292003dc42  OrdinarySuperlevel.lean
'OrdinarySuperlevel.realizes' does not depend on any axioms
'OrdinarySuperlevel.superlevel_vanishes' does not depend on any axioms
9b20c52691c4f31d8d037ed8ad1ffead0ba01c887beb2ba9c535a72c99d55ba4  BoundedFootprint.lean
'BoundedFootprint.prices' does not depend on any axioms
'BoundedFootprint.integral' does not depend on any axioms
'BoundedFootprint.vanishing_upper' does not depend on any axioms
4d708d43dbf9cc5dc794b3264f88f158c9e7131ea2ce41b3818b7cbc43f378f3  FootprintHeightBand.lean
'FootprintHeightBand.exact' does not depend on any axioms
a90841539c9ff71ee109de6a3ffc30d928016105de27690eb633a240e51e92b7  SpikeLadderBinaryBudget.lean
'Spike.Stack.Twin.Secant.Strip.Survey.Scatter.Transform.Lattice.Stairs.PeakLadder.Segment.findBudget' does not depend on any axioms
0f0ca1d4b689162beceffaa38074c5549fbffed6a2049df8a807468dfd106bee  SpikeLadderBinaryCost.lean
'Spike.Stack.Twin.Secant.Strip.Survey.Scatter.Transform.Lattice.Stairs.PeakLadder.Segment.split_order' does not depend on any axioms
'Spike.Stack.Twin.Secant.Strip.Survey.Scatter.Transform.Lattice.Stairs.PeakLadder.Segment.child_bound' does not depend on any axioms
'Spike.Stack.Twin.Secant.Strip.Survey.Scatter.Transform.Lattice.Stairs.PeakLadder.Segment.comparisons' does not depend on any axioms
'Spike.Stack.Twin.Secant.Strip.Survey.Scatter.Transform.Lattice.Stairs.PeakLadder.Segment.award' does not depend on any axioms
```
