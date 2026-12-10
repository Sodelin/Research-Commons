# Verification and scope

Run `lean SplitPlaneFiniteCore.lean` and `lean LatticeBoundaryCore.lean` under Lean 4.19.0 commit 6caaee842e94. [The kernel receipt](LEAN.txt) covers exact finite plane-cell tests (476, 924, and the broad 2,072-cell guard), lattice arithmetic and all 39 inequalities of the embedded radius-two weighted transition table. The hand reductions of planar geometry, equality-type and range coverage, traversal coverage, and the continuous local inverse are not fully formalized; none of the stated kernel checks uses `sorryAx` or a native decision axiom.

- Run the three named BBBB, BBBC, and CCCC `*-plane-replay.py` files and `python3 -B six-seven-all-five-B-C-mixed-replay.py`. These use the standard library; they check finite integer cells rather than arbitrary weights. Two independent hand audits cover the reduction to those cells, rank-one tests, and A+B/C. BBBC also follows from the earlier general consolidation implication; its supplied alternate plane calculation is not claimed new.
- Run `python3 -B verify-central-hexagon.py` (existing SymPy). It reconstructs the exact low-order determinant, verifies both exceptional-field rank and polynomial gcd certificates, and checks exact cubic variation coefficients and two physical fixtures. The degree-eight local inverse and pairwise degree-four lower bound are hand proofs. The lower bound concerns initial moments, not full X-rays.
- Run `node cycles/verify.js`. The exact finite sweep regenerates 12 states and 39 local transitions, and checks the radius-two one-sided potential; it also verifies the radius-two both-extreme literal cycle and finite arithmetic fixtures for the radius-parameterized ladder. The uniform boundary exclusion and explicit ladder, not extrapolation from those fixtures, prove the all-R theorem.

[Exact run receipt](REPLAY.txt).

