# Signed derivatives along represented approaches
2026-12-14 13:10 UTC · Nolan Downard research program

- [NamedSecant.lean](NamedSecant.lean) extends the signed anchored difference-quotient limit from rational arguments to arbitrary represented in-window approaches positively apart from the fixed center. The proof widens each input into a shrinking rational envelope, transfers late quotient comparisons through this envelope, and restricts back to the original input. Supplying rational primitive readings and the existing metric derivative for an exact rational graph is still required. This is not the stronger assertion with both endpoints moving independently.
- [SignedCut.lean](SignedCut.lean) supplies the side lemma for this extension.
- [LevelSigned.lean](LevelSigned.lean) provides a distinct route: with signed derivative convergence at every completed center against rational arguments and continuity of the represented ordinate families there, derive pointwise traps and coherence of both primitive and ordinate readings. With supplies and the bar condition on a positive-width window, all sufficiently fine certified readings recover both strict endpoint-increment tests. No exact rational ordinate graph or separate Cauchy premise. It does not establish that every ordinary derivative is continuous.
- [LevelZero.lean](LevelZero.lean) handles coincident endpoints. Any time-dependent tag predicate, even an empty one, permits the empty table; every table has zero reading. If primitive readings are supplied, agreement with the endpoint difference holds exactly when those readings are Cauchy. `of_signed` combines both width cases and requires density supply and the bar only for positive width.

These are distinct inputs and conclusions. The represented-approach derivative extension does not yet remove derivative-field continuity from the approximate reverse result. Neither route identifies the certified partition family with arbitrary global meshes or the Lebesgue integral.

Independent stock Lean 4.19.0 replay (6caaee842e94), exit zero. All 23 displayed axiom probes reported no dependencies; the theorem hypotheses remain in force.
- SignedCut SHA-256: `66ec6a76023fd01e6c4a2851b57ffe0f3b54b766f3b6e30a28e3b5572d0b99da`
- NamedSecant SHA-256: `e79ae2dfbd23834df2eed538b54d7f6ad13114df6bb9bcd7fde3fec42a314045`
- LevelSigned SHA-256: `e6543358360047b0588f1af032e7afe14c7b714a8a70d105b97b494eca2cd198`
- LevelZero SHA-256: `377e6be1b3b8a3f996004be1df313ec736c3cd5c6db1de1409f6b12608b85a28`
