# Chart-independent finite paths and sharp radix stopping

**Exact chart transitions.** Any two admitted chart representations of the same completed Cartesian point give equivalent Cartesian readings. The next quarter chart exists exactly when the current represented parameter is in the closed interval from zero to one. The rational transition sends t to (t−1)/(1+t); the finite-sample form clamps negative observation noise at zero to remain valid at the endpoint. An arbitrary source observation at precision 128k suffices for a target parameter readout at precision k. This statement requires an admitted source chart, not an oracle selecting a unique global chart.

**Chords and polygons.** Independent recodings of each vertex that preserve the represented Cartesian ordinates leave both strict length cuts unchanged. This covers arbitrary finite shared-seam paths, including closing chords and zero-length edges, with no monotone-order assumption. The formal length is scaled by four. The result asserts recoding invariance of an existing path, not that arbitrary closed paths lie below the circle perimeter.

**Least semantic stopping depth.** A layer has full future distinguishability exactly when its visible offset count T is at least the current reduced modulus Q less the next reduced modulus Q′. If the inequality fails, the missing offsets T and T+Q′ yield different candidates that agree at all future tests. The compiler stops at the least depth satisfying the condition, continues to recognize canonical MSB-first input, and uses the minimum number of states even if errors before a fixed cutoff are disregarded and a positive prefix is fixed. For decimal divisibility by 16 it stops at depth one rather than two and uses nine states. This proves minimal semantic depth, not optimal wall-clock time or identity of the deeper compiler's numeric state names.

**Verification.** Independent Lean 4.19.0 (commit `6caaee842e94`) replay exited zero in all eight modules, with 69 printed axiom probes clear and no added axiom declaration or sorry/admit. Replay in this order against the preceding modules with `LEAN_PATH=.`. [Receipt](CHART-POLYGONS-AND-SHARP-STOP-LEAN-RECEIPT.txt).

| Module | SHA-256 |
| --- | --- |
| [CircleTransition.lean](CircleTransition.lean) | `a49202360eabbc92240c15d04c621b70f278c6d702258adfebd0893fae913d8e` |
| [CircleQuarterChange.lean](CircleQuarterChange.lean) | `4b33119df74180f53759df38eef1e0863b36c32c2cbd65e0a1bc2a06b22009eb` |
| [CircleClosedChange.lean](CircleClosedChange.lean) | `8d67a4436e2db97eee5ff5a8442753681343a4819496dfd7802d54252d57583e` |
| [ChartDrift.lean](ChartDrift.lean) | `844c5dd34b8c7764eca0742e2a31c00786deaae2aada592f1cb4b2b558f35bc3` |
| [ChartMeasure.lean](ChartMeasure.lean) | `f1e8743996b234e06c381152082c81d84dae5b7bd6aa0a3ebd68d95b40bef1dc` |
| [ChartPolygon.lean](ChartPolygon.lean) | `7e7250f46d8ca6173a33aa2841d0b8eba149ad3d52d880bef2e980c67f646e10` |
| [SuffixSharp.lean](SuffixSharp.lean) | `7f6c765f5b9520a1a6a1444231b6ff11eb7e751b4a30a60dcb4da9056bcaf3e5` |
| [SharpCompiler.lean](SharpCompiler.lean) | `39ef257f5e0adcc2948ce49081bf24970d9fc5dff9989946aeecf9a560c9aa69` |
