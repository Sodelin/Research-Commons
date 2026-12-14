# Constructive local circle inverse, quadrant selection, and direct decoder

Nine source hashes matched and were independently replayed with Lean 4.19.0 commit 6caaee842e94. Each exited zero and all 69 printed axiom probes were clear.

- **CircleResidual, CircleParameter, CircleNorm, CircleReadout.** For represented Cartesian coordinates in the explicit first-quadrant domain, an independently quantified unit-norm cut condition is equivalent to a unique completed chart parameter. A sufficiently precise rational readout of that parameter yields both coordinate readouts. This does not infer the quadrant.
- **CircleChoice, CircleLLPO, CircleOverlap.** For the formal restricted family of fast rational unit-circle streams, choosing an exact weak quadrant uniformly is equivalent to the disjoint-search form of LLPO. At the boundary, arbitrarily long identical prefixes can still require opposite signs, while a single observation guarantees overlapping signs to strict tolerance. This scopes the exact-selector cost; it does not rule out overlap-based numeric coverage.
- **SuffixEuclid, SuffixDecode.** A Euclidean inverse and explicit residue-block lift give a representative for every state directly, with no residue search or cache. The compiled transitions and runs agree with the previously verified optimal machine. This is not a runtime benchmark.
