# Verification and scope

Run `lean SplitVectorCore.lean` and `lean LatticeMidpointCore.lean` with Lean 4.19.0 commit 6caaee842e94. The [kernel receipt](LEAN.txt) covers the exact integer split-vector interpolation obstruction, lattice arithmetic and one radius-two literal cycle, not the real geometric or arbitrary-menu proofs. No `sorryAx` or native decision axiom appears.

- The one-six-view exclusions are hand proofs. Two independent audits cross-checked the tier equations, split identities, concurrency counts, and DDD case, including both positions of the S split in the hierarchy. The proof's finite-polynomial dependency is the previous all-menu exactly-two-six result, not a new unbounded search.
- Run `python3 -B verify-adjacent-extrema-degree-eight.py` and `python3 -B verify-nonadjacent-schwarzian.py` (the latter uses existing SymPy exact root counts). The first checks exact chamber examples and ratio identities. The second supplies strictly positive rational-function witnesses on one closed interval, which persist on an open chamber. The continuous negative-Schwarzian and local-inverse arguments are hand.
- From `cycles/` run `node verify.js` and `node symmetric.js`. The first checks the new ladder and compares the compressed decision against millions of bounded literal traversals; no universal boundary prediction follows from those probes. The second checks the exact midpoint ray using all 217 local inequalities and 128 literal cycles. The strict lattice layer obstruction and unbounded pump are hand proofs.

[Exact run receipt](REPLAY.txt).

