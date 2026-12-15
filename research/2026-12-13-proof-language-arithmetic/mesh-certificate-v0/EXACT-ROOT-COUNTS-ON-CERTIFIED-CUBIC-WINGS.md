# Exact root counts on certified cubic wings

An ordered rational cut list with nonzero internal seams and verified monotonicity on every cell now yields a certified exact count of all completed roots. The executable counter reads each seam once and shares its numerator between neighboring tests. The count is not an estimate or a count of sample hits; it is in bijection with the distinct root classes of the original polynomial. Equal rational readouts transport the entire panel to the original raw representation.

For any genuine cubic, the derivative is quadratic. Its weak sign across any closed rational cell is decided by the two endpoints and its rational vertex, if in the cell. An exact integer Simpson identity promotes that weak sign to strict monotonicity for the cubic, in either direction: at distinct points the quadratic derivative cannot vanish at both endpoints and the midpoint. In particular, a zero derivative at a stationary endpoint is not an obstacle.

The cubic compiler checks that a proposed rational cut list meets these conditions, then produces an exact count. The fixture x³−3x on [−2,2] gives three roots using cuts −1 and 1. It correctly rejects an unsplit interval with changing derivative sign. A distinct regression x³−3x+2 has a zero internal critical seam at 1, so the simple cut verifier rejects it: both adjacent closed cells contain the same root and independently counting the cells would duplicate it. This pass does not yet generate all useful cut lists or handle critical seams that are roots.

- [MonotoneRootChain2250](MonotoneRootChain2250.lean)
- [RootChainFromCuts2250](RootChainFromCuts2250.lean)
- [CubicDerivativeSigns2250](CubicDerivativeSigns2250.lean)
- [CubicSimpsonMonotone2250](CubicSimpsonMonotone2250.lean)
- [CubicThreeFixture2250](CubicThreeFixture2250.lean)
- [CubicCutCompiler2250](CubicCutCompiler2250.lean)

Lean 4.19.0 independently replayed all six files with exit 0. Main declarations use propext and Quot.sound, not Classical.choice or sorryAx.
