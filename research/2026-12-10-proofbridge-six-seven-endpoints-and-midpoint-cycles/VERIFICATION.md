# Verification and scope

Run each of `SixSevenCore.lean`, `HexMomentChamberCore.lean`, and `MidpointCycleCore.lean` with Lean 4.19.0 commit 6caaee842e94. [The kernel receipt](LEAN.txt) covers integer determinant and cycle-orientation arithmetic, small cofactor ceilings, cleared quadratic discrepancies, the chamber sign-count and pin budgets, midpoint residue separation and labels, and the strict integer cutoff. The proofs concerning planar convex separation, arbitrary positive real masses, analytic local inversion, and arbitrary menus are not fully formalized.

- `python3 -B six-seven-four-row-replay.py`: 7,344 primitive weight/row setups, 1,528 balanced marginal partitions, eight pairs of partitions, zero compatible triples. An independent exact-cover implementation reproduced all four counts. `python3 -B six-seven-three-six-line-replay.py`: exact integer mass-block and partner capacities, six profiles and one case removed by hand. The four-six-fiber case, concentration and consolidation are hand arguments. For the exactly-two-six case run `python3 -B six-seven-two-six-all-menu-replay.py` (SymPy) and `python3 -B six-seven-two-six-all-menu-independent-replay.py` (standard library). Both exactly check the same 840 systems and find the stripped maximal-minor gcd is constant at every system. This excludes all parameter values except the purposely forbidden repeated-direction values 0 and 1, not just numerical sample directions.
- `python3 -B verify-degree-eight-and-anchors.py`: exact integer/rational evidence for the pinned, transverse-extrema, collision and sign-variation arguments, including a degree-seven example and 48 explicit one-view sign extremizers. The local inverse is proved separately.
- `node cycles/verify.js`: 645 small exhaustive menus/multipliers, 212,170 traversal words, and 1,011 literal ladders, treating row and column collisions separately. The full iff criterion is the hand proof, not finite extrapolation.

[Exact run receipt](REPLAY.txt).

