# Ellipse perimeter: local certificates, mesh argument, and a golden split

## Lean-checked pieces

- [RootTick](RootTick.lean) gives a constructive terminating binary search and a square-root bracket one rational tick wide for every nonnegative rational radicand, including zero. Independently scaled brackets for equal radicands overlap. It applies directly to every exact rational ellipse chord, without first defining square roots as completed reals.
- [EllipseVariation](EllipseVariation.lean) derives the secant vector on independent rational coordinates and proves the squared bound for adjacent secants by exact polynomial identities. For either axis bounded in absolute value by M, their vector difference is at most 2M times the distance between the outer parameters, after interpreting the cleared inequality. [EllipseScalar](EllipseScalar.lean) transports lower/upper norm certificates across the adjacent comparison, including zero lower norms, without a completed square root.
- [EllipseBounds](EllipseBounds.lean), [ChordTriangle](ChordTriangle.lean), and [ChordTickTransport](ChordTickTransport.lean) independently verify the squared-weight bracket, square-root variation with a positive floor or without one at square-root order, and the triangle inequality and comparison directly for rounded receipts.
- [EllipseGuard](EllipseGuard.lean) shows the axis-based floor is sharp even on arbitrarily short, nonconstant chords and disappears exactly at a zero minor axis. [EllipseCollision](EllipseCollision.lean) checks the finite witness behind the hand example: axes (17,1) and (13,11) share the same endpoint quarter chord. The first quarter's length is at most 18 by coordinate variation; the other exceeds 18 using two chords through parameter 1/2. The hand passage to actual geometric arc length is not part of the Lean file. This rules out one endpoint chord determining the perimeter, not chord refinement as a whole.
- [GoldenSplit](GoldenSplit.lean) demonstrates the exact golden split and forward/backward Fibonacci update using formal coefficient pairs with the golden quadratic as a rewrite. No logarithm or angle is assumed. The interpretation of the smaller share of a full turn as about 137.5 degrees is the ordinary geometric identification; choosing an additional multiplicative radial factor is what produces a logarithmic spiral, not the angle alone.

## Hand gluing, not yet replayed end-to-end

For each rational partition of the quarter chart on the unit parameter interval, use the norm of the secant over each nonempty cell as its constant speed and round down to a rational tick. Multiply each rounded speed by its own parameter width, so the sum approximates the polygon's chord length. For two independently chosen partitions, on each overlap choose a rational point in that overlap. Two adjacent comparisons take each secant to the diagonal secant at that point, with error at most twice the axis ceiling times that cell's width. Compare the norms by the reverse triangle inequality, then add the two rounding widths. The overlaps have total width one; the two sums therefore differ by at most twice the axis ceiling times the sum of the mesh widths, plus the two rounding widths. This is an all-mesh Cauchy argument on paper and needs no preceding formula for ellipse perimeter. The integral-library and geometric-arc-length identification, and the end-to-end Lean overlap sum, are separate obligations.

Native Lean 4.19.0, commit `6caaee842e94`, independent exit zero. Main displayed theorems print `propext`, `Quot.sound` or fewer, with no choice or sorry. Build local imports first; reference EllipseChord from the prior checkpoint.

- `EllipseBounds.lean`: `014e7ef8a970e347058d0667de72dbdd14bc944f2b04ff0989d7b9b8675745d6`
- `ChordTriangle.lean`: `28702d727d53afbd664611cd71ab9d514a0ec191658268d63271bcf465ae1e65`
- `ChordTickTransport.lean`: `ed2af677f207124bb8fae6171974790ad305ef5c77c1b961cfa199fe334bcbcf`
- `RootTick.lean`: `a5e2882788468a99eb6b2e004e75f4f2f46ec44dac9f8bc637886a78c6f1a1d1`
- `EllipseVariation.lean`: `20a384ba070cc524877adce91aad295afd831955dd38d1fd382d7c38ac9baf00`
- `EllipseScalar.lean`: `d8a0e6c9d455b20369f033ddbc7a73fd71b78d8bad4cfe5887e38a097be7a08a`
- `EllipseGuard.lean`: `ba9aef8b606fd293169c5be5ed6a02d3ea8bb440d084f6fdde7713782acdfd18`
- `EllipseCollision.lean`: `492d6650edcb257383aee9082e64ac7cb86c52d79c8ed304ea63780f6e113a80`
- `GoldenSplit.lean`: `24b8235e247e3b3fb3575f87d7a63ea9d230a5264841f1b2b693d55b0d27986e`
