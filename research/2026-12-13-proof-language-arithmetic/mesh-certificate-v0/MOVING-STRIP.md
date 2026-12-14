# Moving boundary: a general remainder budget

The [two-track example](TWO-CALCULUS-TRACKS.md) checked one moving-cut calculation. This extends it to a general hand proof with a checked finite strip accounting rule. The fixed-cell adaptive refinement result stays separate.

## Hand argument

Start with two integrable height functions, one on each side of an interior cut. To compare two nearby times, first update both heights on the two old fixed intervals. Then account for the strip swept by the cut: integrate the new left height minus the new right height on that strip. Reverse its orientation if the cut moves left. This is an exact decomposition by additivity of integrals; the two old intervals don't need to be rebuilt around the moving cut.

Supply first-order approximations for the bulk changes on the old intervals, each with a quadratic error budget. Supply a velocity for the cut, with a quadratic bound on displacement missed by that velocity, and a bound on how far the cut moves per unit time. Near the old cut, supply separate time and space bounds on how fast the height jump can change.

Freeze the jump at its old cut value. Its product with the cut velocity is the boundary contribution to the derivative. To bound the error, first charge the displacement missed by the velocity against the magnitude of the old jump. Then charge time variation of the jump against the full swept width. For the spatial variation, charge distance from the old cut across the strip. The distance cost is a triangle: half the swept width times the maximum distance. This is valid in either direction. Since the cut movement is bounded by a constant times the time step, all three strip charges are quadratic in that step. Join them with the two bulk budgets. No differentiation-under-the-integral rule was used beyond the supplied bulk approximations; deriving those from a pointwise derivative is a separate task.

## What Lean checks

[MovingStrip.lean](MovingStrip.lean) uses scaled integer data. A cell carries a width and a signed residual. Its allowed residual is bounded by a constant-rate charge and a distance-rate charge. The distance integral is represented in doubled units to clear the factor of one half. Lean checks that this distance budget telescopes when cells join, that two-sided local residual proofs imply a two-sided bound for an arbitrary finite strip, and that reversing the orientation preserves the magnitude bound. These are real finite accounting statements; the code does not assume a midpoint sample bounds the whole cell.

The analytic inputs above still have to generate those local receipts. Formally connecting their limits to the completed real calculus, and verifying the bulk regularity for a new application, remain separate tasks.

Stock Lean 4.19.0, Init only, exit zero, chunk b518d2. Source SHA-256 eb04358a77a06a28aef643fb231847cbf92075e6ec13992da7d0f0fab036a5f4. All four printed theorems use propext and Quot.sound only; no Choice or sorry.
