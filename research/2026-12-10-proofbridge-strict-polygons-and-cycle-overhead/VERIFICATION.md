# Verification and scope

The mathematical arguments and reductions are in the companion notes. No Lean check is claimed for continuous profile variation, the uniform real Lipschitz inverse, graph extremality, the projection-measure argument, or the complete weighted enumeration.

## Lean kernel replay

Lean **4.19.0**, commit **6caaee842e94**, Linux x86-64. Run `lean FILE.lean` on each file from the packet directory. The axioms printed by Lean are shown in [the receipt](LEAN.txt); none include `sorryAx` or a native decision axiom.

| Source | Checked statements |
|---|---|
| [PentagonCore.lean](PentagonCore.lean) | The only disjoint-edge noncrossing matching among the 16 cases; all 24 Gardner ray cross ratios exclude the golden and harmonic identities. |
| [HexFixture.lean](HexFixture.lean) | The explicit all-tied hexagon has strictly positive cyclic triple determinants and exactly three tied views at each vertex. |
| [HexMomentNull.lean](HexMomentNull.lean) | An independent fixture and direction annihilate every moment derivative through degree 5; this direction is visible in degree 6. |
| [CofiberWitness.lean](CofiberWitness.lean) | Four finite positive integer adjacency witnesses for the spectral cutoff. |
| [WeightedGeometryCore.lean](WeightedGeometryCore.lean) | Fourteen integer row identities, under the given seven first-three-view systems, force seven cross-sign center equalities. |
| [CycleOverheadCore.lean](CycleOverheadCore.lean) | Abstract interval capacity and arithmetic combining bounds with exceptional destination counts. |

## Exact finite checks

From the packet directory, `python3 verify-pentagon-peeling.py`, `node verify-pentagon-hub.js`, `python3 verify-pentagon-grid.py`, and `python3 verify-hex-moment-null.py` check the angular certificates, 848 strict grid pentagons, a hexagon where peeling fails but the derivative is injective, and the separate degree-five hexagon obstruction. Grid tests use modular rank to certify rational rank; the last test uses exact rational elimination. None alone establishes the analytic uniform inverse. The separate exhaustive hexagon certificate uses the four source files and commands in [the hexagon note](Hexagon-Lipschitz-Stability.md). It tests 1,184 normalized topologies and computes exact polynomial minors on four strict affine families, with an independent exact simplex-moment audit of the 40 strict points and four exceptional parameters (rerun `python3 verify-hex-simplex-audit.py` after generating the topology file). The weight-ratio restrictions on the balanced and alternating 6:6 branches are hand arguments.

Compile and run the three C++17 programs, then `python3 weighted57-geometry-check.py` and `python3 weighted57-first-three.py`, using the commands in [the weighted 5:6](Weighted-Five-Six-Obstruction.md) and [5:7](Weighted-Five-Seven-Obstruction.md) notes. The 5:7 C++ program generates two small text files in the working directory; these are regenerated, not distributed in the packet. The balance stages were independently checked with the different prime 10007 and gave identical survivor bytes. Symbolic minors, direct first-three-view integer row identities, canonical relabeling coverage, and the spectral hand proof are independent cross-checks. See [the public-safe replay receipt](REPLAY.txt).

The integer example `node minimum-projection-lines.js` separately checks four vanishing signed projections and the two cofactor extreme chains. It is not a convex-separated instance.

Run `node cycles/verify.js` for 600 primitive unions, 20,887 bounded interval/capacity configurations, all 705 sparse potential edges, and 128 literal cycle repetitions. The general connectivity argument and unbounded repetition are proved by hand.

