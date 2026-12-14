# Actual closed-polygon midpoint comparison

This closes the shared-readout gap left by [the triangle and polygon pass](TRIANGLE-AND-POLYGON-HARD-PASS.md) for uniform midpoint partitions.

- [Polygon.lean](Polygon.lean) constructs one positive coordinate scale and one fixed shape budget for any closed integer polygon whose closed edges avoid the pole, including repeated vertices and self-crossings. For every positive resolution it constructs one positive integer stock for the entire generated triangle roster, the original polygon edges, and all four reference-diamond edges. Their boundary receipts are actual reciprocal midpoint samples, not an abstract alternating charge assumed to obey a defect bound. The gap between the normalized polygon reading and the signed east-ray crossing count times the normalized unit-diamond reading is at most six times the number of edges times the fixed budget, divided by the squared resolution, in each coordinate. The precise guarded theorem composes with the already checked edge avoidance equivalence.
- [TriangleEdgeStock.lean](TriangleEdgeStock.lean) works in the opposite direction: independently rescaled copies of one physical edge with different exact positive stocks agree after clearing the stocks, and oppositely oriented complete readings cancel when the physical partition is indexed in reverse. No common stock is required as input to this cancellation.
- [TriangleTags.lean](TriangleTags.lean) and [TriangleTagGuards.lean](TriangleTagGuards.lean) verify arbitrary rational tags on the **same uniform triangle partitions**. The existing vertex-separator construction supplies every legal tag's denominator guard, with no new geometric condition per sample. The first-order error bound holds for all those tags given a positive common stock and exact tagged receipts; their construction and arbitrary nonuniform partitions are separate.

The polynomial rate is an all-resolution result, not a finite experiment. We have not yet identified the reference diamond's strict names with the previously verified square/circle family in Lean, nor proved arbitrary nonuniform mesh or the full Cauchy integral formula.

## Native verification

Lean 4.19.0, commit `6caaee842e94`, exit zero in independent replay. Printed principal theorems use only `propext` and `Quot.sound`; `pay_stretch_iff` prints only `propext`. Neither `sorry` nor new axioms. The polygon and arbitrary-tag work used GPT-6.3 Astra and was independently replayed. From the preceding checkpoint build `PairedContourJoin`, `TriangleResidual`, `TriangleSupply`, `TriangleMargin`, `Slit`, and `TriangleEdgeOrientation` as applicable, then compile these files using `LEAN_PATH=.`.

- `Polygon.lean`: `28e37eb6aefc6618f17511da9a722dc4690bcda24d6ca1df9a27f70a41441ea9`
- `TriangleEdgeStock.lean`: `a1e5d509996d1c6315333cc50248ca76d32bc660f867cb36b85978712505305b`
- `TriangleTags.lean`: `9bcfd2e64399ed8dfc5d92fd031649a8938df1240f1cddcb2aa3f0066a6c92c3`
- `TriangleTagGuards.lean`: `624293769832a0aa11a2aa73ce10900019b704d3a131b1f5e59ede5de7e2af8b`
