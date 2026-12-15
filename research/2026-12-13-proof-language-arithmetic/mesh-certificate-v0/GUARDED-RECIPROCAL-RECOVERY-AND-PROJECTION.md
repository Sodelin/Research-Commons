# Guarded reciprocal recovery and projected replay

This checkpoint extends [all-degree rational polynomial recovery](ALL-DEGREE-RATIONAL-POLYNOMIAL-RECOVERY.md) beyond polynomial primitives.

- [WindowPacket.lean](WindowPacket.lean) localizes the secant-to-ordinary-recovery theorem to the window where its guard is valid. It constructs the finite atlas for the reciprocal of the coordinate on any ordered rational interval strictly to either side of zero. The endpoint signs supply the denominator bound; no externally supplied compactness or gauge witness is required. Intervals containing the pole are not covered.
- [FiniteInverseChange.lean](FiniteInverseChange.lean), [FiniteSecantProduct.lean](FiniteSecantProduct.lean), and [FiniteQuotientChange.lean](FiniteQuotientChange.lean) verify exact guarded inverse, product, and quotient secant identities. The quotient identity needs genuine separation from zero at its two endpoint denominators. This packet does not yet establish the joint-window modulus or integral recovery for all guarded polynomial quotients.
- [SpikeLadderSwitch.lean](SpikeLadderSwitch.lean) resolves the arbitrary-ladder crop comparison: for any shifted shell and a budget of k plus one cuts, compare the absolute retained shell integral with the magnitude at the first omitted inner seam. The keep candidate is optimal on or above that reading; the skip candidate is optimal on or below it. The two candidate scores tie exactly at the reading. This does not classify all possible optimizing cut lists in general ladders.

- [PowerPanelMask.lean](PowerPanelMask.lean) verifies literal equality of the XOR checker on every positional bit list after effective-coordinate projection, even for malformed lists. It preserves the full set of shortest masks, including ties. Inconsistency of selected rows and inconsistency of their single XOR aggregate are deliberately kept distinct.

[Independent replay](GUARDED-RECIPROCAL-RECOVERY-AND-PROJECTION-REPLAY.txt) records exact source hashes, the compiler, 32 axiom-free checks, and the executable mask fixtures.
