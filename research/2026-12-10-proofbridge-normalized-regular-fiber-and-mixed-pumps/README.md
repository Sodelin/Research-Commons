# ProofBridge: normalized regular fibers and five-offset length bounds

## Polygon reconstruction

The [normalized mixed moments through degree N−1 determine a regular N-gon's rotation orbit](normalized-regular-fiber.md) among convex polygons with at most N extreme vertices. No area measurement or inscribed-circle assumption is required. The proof compares projections against rotated versions of the regular reference and uses sign changes to trap every matching compact convex competitor between the reference's inradius and circumradius disks. The vertex cap is needed for equality. `RegularTailArithmetic.lean` verifies the integer tail-count case split only; the profile sign argument, support geometry and inverse claims are analytic.

- [Sharp regular-reference calibration](regular-two-scalar.md): two actual degree-N directional scalars whose phase difference is not a multiple of π are sufficient and necessary for simultaneous global identification and pairwise local Lipschitz stability. This is a minimum number of *additional scalars for that baseline*, not a minimum baseline degree for arbitrary N.
- [Single-axis tradeoff](regular-one-scalar.md): one symmetric measurement can identify a known reference globally but has a sharp square-root reference estimate and fails pairwise injectivity.
- [Effective calibration design](effective-calibration.md): a finite semialgebraic method, not an implemented optimizer or efficiency bound.
- [Harmonic-only alternative for centered cyclic competitors](centered-cyclic-harmonic.md), [coefficient constraints](harmonic-coefficient-constraints.md) and [vertex weights](harmonic-weight-identity.md). The general Green transform and recurrence are classical.
- [Radial moment ratio](radial-ratio.md): exact global minimum in the tangential subclass; unrestricted strict local result and a separate full triangle result. No unrestricted global minimum claimed at N≥4.

## Cycles

- [Mixed finite pump library](mixed-upper.md): universal constructive upper bounds for a≥7 and exact optimization *within the specified library*. At a=12, winding 55, it constructs 787 rows instead of the earlier 823.

Replay: `node mixed-upper.js` and `lean RegularTailArithmetic.lean`. The finite mixed-pump replay checks the arithmetic optimizer and selected literal witnesses; the hand proof gives the scope for all a and m. See the [preceding packet](https://github.com/Sodelin/Research-Commons/blob/ba56cb5559a845de6fa87b0ead0bdfa35b621c46/research/2026-12-10-proofbridge-calibrated-polygons-and-a9/README.md) for the exact a9 law and prior upper constructions.
