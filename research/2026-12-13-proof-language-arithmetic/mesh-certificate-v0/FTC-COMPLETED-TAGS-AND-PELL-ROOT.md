# Completed-tag partitions, the Pell root, and the cost of waiting for separation
2026-12-14 13:20 UTC · Nolan Downard research program

- [CompletedGauge.lean](CompletedGauge.lean): given rational primitive supply, a signed derivative at each completed center, and binary bar compactness, produce a finite binary partition with rational seams. Every leaf has a completed tag in the closed cell and an assigned derivative whose rational bracket is arbitrarily narrow; compatible tilted increments enclose the primitive on the entire cell. No continuity assumption on the derivative field or global modulus of continuity. This is partition supply and cell control, not yet the finite accumulation/convergence theorem. The assignment relation must provide a correct derivative at each center; the theorem does not certify any other values that may happen to satisfy that relation.
- [DirectBand.lean](DirectBand.lean): for an arbitrary supplied Cauchy slope, the approximate linear integral converges to width times slope on every positive-width rational interval. The valid tag ordinates share a slope band, so this case uses neither bar compactness nor derivative continuity.
- [PellSquare.lean](PellSquare.lean) and [PellIntegral.lean](PellIntegral.lean): the Pell name is uniquely characterized by positivity and its independently sampled square agreeing with two. The unit-interval integral gives exactly that positive irrational cut, with no compactness premise or completed-field import. This is a concrete unconditional example relative to the Lean substrate; not a general axiom-removal theorem for calculus.
- [RateMarkov.lean](RateMarkov.lean): for supplied Cauchy names, mere non-agreement gives only double-negated positive apartness. For first-hit streams, a rule supplying actual signed quotient readings on the basis of non-agreement is equivalent to Markov's principle for decidable predicates, even for a constant-zero primitive. The general rule implies Markov; a converse for all relational names is not claimed. This is about supplying a quotient, not about a vacuous convergence claim when no quotient reading exists.

Independent stock Lean 4.19.0 replay (6caaee842e94), exit zero. Of the 33 probes, 24 have no printed dependencies; nine Pell probes use only propext and Quot.sound. No choice or sorry. Mathematical premises remain explicit.

Source SHA-256:
- RateMarkov.lean: `7e5814ea45b9023bf530732cb96311ad0808d326af3ad4b63b3a23aec1546d24`
- CompletedGauge.lean: `eb7b36e281a2505058a0f62e949b2d6161c94e8e4fe9d37d280043377c11ce82`
- PellSquare.lean: `885e754b73bd6875523b381a021ce6319f6773868586ce399289c1fa5bf96556`
- DirectBand.lean: `f4294623504c9bd388b5226648e134afb4319686f89289e10e1117f0dbf0b8d7`
- PellIntegral.lean: `057126fc0fed2ca0b410592408e1e8fe95a6edc894eccc1bc3ea556f2bbe4a5e`
