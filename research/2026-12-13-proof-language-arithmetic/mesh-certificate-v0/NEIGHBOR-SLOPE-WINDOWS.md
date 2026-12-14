# On-demand neighboring checks certify endpoint slopes

Nolan Downard's derivation-language project. Continues [local exact slope receipts](LOCAL-TAG-RECEIPTS.md).

[NeighborSlope.lean](NeighborSlope.lean) uses no existing real or calculus library. If each neighboring segment of a finite window obeys the same cleared signed slope bounds, the bounds telescope to the selected endpoints. The segments may have unequal lengths. A witnessing grid can use independent positive coordinate and readout scales; the bounds transfer back by cancelling their common positive factor. No real division is needed in the checker.

The resulting universal interface takes a witness for each requested endpoint pair and tolerance. There is no requirement to pick one master grid or read every pair of points on a chosen grid. The endpoint values must agree with the samples being certified. If witnesses stop at a fixed resolution, the general statement does not follow. This theorem consumes the local grid witnesses; it neither constructs them for an arbitrary sampler nor identifies a full derivative on real inputs.

Stock Lean 4.19.0 accepted the exact source. Axiom reports are included; SHA-256 `f7df4ceb8ea9d9ba4a3b9a5a704a701d08f143e2e0c216fb9039b0858a3a2004`.
