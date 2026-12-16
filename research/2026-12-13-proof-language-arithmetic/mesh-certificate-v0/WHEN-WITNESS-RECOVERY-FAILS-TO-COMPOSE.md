# When witness recovery fails to compose

Compare recorded flip counts (natural numbers under addition) and erased flip counts (a bit under xor). Both act on a Boolean switch. Mapping a recorded count to parity preserves composition and the endpoint for every count and initial state. Each bit even has a computable representative: zero or one flip.

No choice of representative can be both a section and preserve identity and composition. If one flip is represented by n, two flips have erased bit zero, so n+n must equal zero. Then n=0, which fails to represent one flip. This separates agreement of outcomes, computable individual witness recovery, and coherent witness recovery across composition. It is not a general decision theorem or the separate affine dimension bound.

Lean 4.19.0 (6caaee842e94) standalone and umbrella compile with exit 0; all four declared lemmas report no axioms. Active incremental closure of 1,594 modules, with 1,541 from the prior clean workspace baseline and 53 incrementally checked. A cold build of the entire canonical public archive is not claimed.
```
207ce543898832b835e2de42ef50793362d0eaffd5a9795f10ea2bf40b1b6229  PointwiseVsCoherentWitness0605.lean
a05307dd8a6ce514f9a62a13008099ed4bea930385d0c3d769e847f4f5dacc8b  CoherentWitnessIntegration0605.lean
```
