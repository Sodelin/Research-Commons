# Turns-first readouts and native ellipse overlap

## From static turns to radius-based measurements

- [TurnPhase.lean](TurnPhase.lean) defines the orientation of an integer turn grid as a residue. Joining turn relations adds the residues with an exact carry in the separate signed winding field; neither has a time variable. One full turn and zero turns have equal orientation and different winding. Thus orientation alone cannot recover full turns.
- [TurnScale.lean](TurnScale.lean) starts with the actual certified full-turn readout from HalfTurn, proves it is positive, and uses it to convert any signed rational coefficient of a turn into a radius-based readout. The conversion has an exact inverse on the same receipt and handles every natural power. A half-turn agrees with the earlier half-turn threshold names; rescaling the radius cancels when the result is expressed in radii. A radian unit is not an input. This is a transport theorem on finite names, not an all-arc geometry or analytic derivative theorem.

## Ellipse local-to-global interfaces

- [EllipseOverlap.lean](EllipseOverlap.lean) proves the exact local scalar comparison for two overlapping secants via the diagonal direction at their common point. Neither adjacent lengths nor a common point value for the two bands is assumed. [EllipseCrossStock.lean](EllipseCrossStock.lean) transports the bound across independently chosen positive scalar stocks.
- [EllipseStock.lean](EllipseStock.lean) proves that a single positive local vector/coordinate stock exists, even for five unrelated parameter denominators, and shows how to construct each exact secant once its denominator divides the stock. [RootClearing.lean](RootClearing.lean) supplies the change-of-stock lemma for scaled square-root brackets; rescaling the endpoints preserves the bracket, but can widen it rather than creating a new one-tick bracket.
- [ScaledEnvelope.lean](ScaledEnvelope.lean) proves exact aggregation of two separately stocked endpoint measurements via an overlap ledger of independent rational partitions, with repeated nodes allowed and signed data. [EllipseUnitMesh.lean](EllipseUnitMesh.lean) specializes to unit-interval grids: pointwise opposite-band comparisons imply the whole lower-total gap with just one rounding tick from the other grid in each direction.

The local overlap comparison, availability of compatible stocks, and exact overlap-to-sum step all pass Lean. A single theorem wiring the raw chart input and its independently constructed root receipts into the hypotheses of the final mesh theorem is still a separate obligation. The [hand perimeter argument](ELLIPSE-PERIMETER-RECEIPTS.md) explains the composition without assuming the standard ellipse perimeter formula. No whole ellipse perimeter or analytic length-completion theorem is claimed as kernel checked here.

Replayed with stock Lean 4.19.0, `6caaee842e94`, exit zero. All principal proofs have `propext` and `Quot.sound` or fewer, no choice or sorry. Named imports are from this directory and previous indexed checkpoints. Build imported modules first and use `LEAN_PATH=.`.

- `TurnScale.lean`: `faec505af95b942bcb594a4322bc02ad5a434d929e1eb3b298ce7eaf984f5d2f`
- `TurnPhase.lean`: `6a69fd5fbcd973043c747ba2393c6784cef41ab8f36f281a766434ba464d5876`
- `EllipseOverlap.lean`: `e63ceb4c1f3fcca8e5e2a0454386675faca7f31c085898bbf278295d06b9bfce`
- `EllipseCrossStock.lean`: `1fbf7720aaa6acaea069f71d0adb824b7a696eb5c2f80122dce3046a31ff5f01`
- `EllipseStock.lean`: `08ef23e79fd3798d2d553266bbf36ecab7ffd472ed8b1abd6c7aec18f703b8ce`
- `RootClearing.lean`: `49854ccbfb60c2bcca477471847f6717a8179d2a407570917d9a1c564c0ff5fd`
- `ScaledEnvelope.lean`: `fe16ba37cdc8f4cd692aa6d8f9536b5e2020c31ef9fed0cb3b6303be23ab620a`
- `EllipseUnitMesh.lean`: `cbb83d311f567a64cf6354aa4876355c16601bf2b09fce53435fab27076076ab`
