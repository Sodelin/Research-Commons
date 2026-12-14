# Represented meshes, common turn guards and exact suffix repetition

## Calculus
[TubeCompleted](TubeCompleted.lean) gives strict-cut recovery on positive represented subwindows, with genuine finite represented meshes, moving interior seams, and independent late ordinate precision. [TubeSeam](TubeSeam.lean) proves late independent readings join and establishes exact additivity, even in its abstract form requiring supply of the pieces and Cauchy behavior of the whole rather than a derivative hypothesis. [TubeCenter](TubeCenter.lean) supplies one represented ordinate at every represented center, compatible at all graph precisions; its strict tests are unique. The recovery route still requires dense supported data and the specified uniform local secant law. No claim of unconditional or all-function FTC.

## Turns
[TurnJoint](TurnJoint.lean) gives an explicit two-pass finite test for a common open hemisphere. A represented strict witness exists exactly when a rational one exists and exactly when some genuine frame passes. A successful witness gives eventual success for every genuine sufficiently fine frame; a finite failure alone does not refute existence. [TurnRetrace](TurnRetrace.lean) provides a closed strict zero-count example with pairwise rational witnesses but no global witness.

## Arithmetic readout
[PowerPanel](PowerPanel.lean) shows that for a power of any radix at least two, the whole informative query family consists of the successive all-zero suffix words below the exponent. Each word is necessary to separate an explicit adjacent pair. For a tight panel, a single flipped reply is detectable exactly when each required query appears again among the extras. Entirely new queries cannot substitute in this setting.

## Verification
Nine source modules independently replayed under Lean 4.19.0. [Receipt](REPRESENTED-MESH-FTC-AND-JOINT-TURN-RECEIPT.txt): 62 named probes reporting no axioms. This is a declaration audit, not a claim that the checker itself has no rules.
