# Exact affine integral and local secants

For an integer-affine density on every ordered rational interval, a midpoint grid gives exactly the interval width times the mean of the endpoint readings, at any requested precision. The resulting number is the actual target of both strict tests over all sufficiently fine tables, not merely one successful grid reading. More generally, given a cofinally exact rational reading, the two strict tests characterize that reading exactly if and only if the family is Cauchy.

For positive width the exact average is the unique normalized integral secant. At either endpoint its absolute error is half the width times the magnitude of the density's slope. Both anchors therefore recover their corresponding density values as the window shrinks. Width zero has integral zero and does not define a unique secant; this result is local rational-window FTC, not differentiation of the completed real accumulation function at arbitrary real points.

Boundedness alone does not suffice. A total single-valued binary density, defined by the parity of the reduced denominator, has exact readings zero and one on different tags of the same arbitrarily fine grid. This fails Cauchy and locatedness despite all readings being between zero and one.

Clean stock Lean 4.19.0 replay of the listed modules: midpoint, strict anchor/converse and secant declarations have no printed axioms. Full cut packaging now needs only `propext` in this affine case (the general version listed `Quot.sound` as well). The bounded counterexample lists `propext` and `Quot.sound` on its main statements. There is no Choice or `sorryAx` in these results.

Replay in order after the [affine density](CONSTRUCTED-AFFINE-DENSITY.md) and prior window/cut modules: [AffineMidpoint.lean](AffineMidpoint.lean), [RationalAnchor.lean](RationalAnchor.lean), [RationalConverse.lean](RationalConverse.lean), [RationalFullCut.lean](RationalFullCut.lean), [AffineSecant.lean](AffineSecant.lean), [BoundedGrid.lean](BoundedGrid.lean).
