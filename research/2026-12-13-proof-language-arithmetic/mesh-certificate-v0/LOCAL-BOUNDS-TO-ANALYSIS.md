# Local bounds give grid-independent analytic values

Hand-derived generalization of [circle mesh independence](CIRCLE-MESH-INDEPENDENCE.md).
This is a sufficient criterion for a family of analytic constructions, not a foundation for all analysis.

## The finite argument

On a fixed interval, admit finite ordered partitions that can be merged. Each partition may carry extra local choices (e.g. tags). For each cell of a base partition, provide rational lower and upper bounds that enclose **every** admissible finer score inside it. Assume the score of a refined partition adds over its cells, including when grouped back into coarser cells. Add the local bounds to obtain an enclosure for that partition.

For any two base partitions, merge their breakpoints and choose an admissible score on the merger. The same score lies in both enclosures: grouping its terms according to either base partition proves both inequalities. Thus every lower endpoint is at most every upper endpoint, even if there is no named limit. The argument does not need the chosen grids to be nested, does not require arbitrary raw grid scores to be monotonic, and does not use induction over an infinite sequence.

If enclosures of arbitrarily small width can be produced, their rational lower and upper endpoints define a unique located cut as in the circle checkpoint. For an executable readout, give a rule that finds a sufficiently narrow enclosure at requested accuracy; a bare existence statement does not supply that rule. These are separate finite compatibility, precision, and representation obligations.

## Three applications and their distinct obligations

- **Curve length in any metric space.** Use the sum of distances between successive curve points. The chord is a local lower bound by the triangle inequality. A local upper bound on *every* finer chord sum gives the upper end. For rectifiable curves, the ordinary length is the supremum of all such sums: any test partition can be merged with the base, and inserting points never shortens it. With narrowing brackets, this identifies the cut with length when interpreted in the reals. A quantitative rule that supplies narrow brackets is additional data; ambient coordinates, angles, derivatives, and circle area are not needed for this argument.
- **Riemann accumulation.** Bound the values of a density on each cell by a lower and upper value. Weight by cell length to bound every finer tagged sum. A uniform oscillation bound at the chosen mesh makes the enclosure width at most total interval length times that bound. Continuity with an effective uniform modulus is one way to supply this step. Local tests that only sample chosen points are not sufficient: the rational/irrational indicator on a real interval has tagged sums at both extremes on every partition.
- **Derivative of that accumulation at a continuous point.** On the interval between the anchored point and a nearby point, integrate the band around the anchored density value supplied by continuity. Divide by interval length; for an oriented increment on the left both signs reverse and the same band survives. The resulting average lies in the original density band. Shrinking the distance makes this band arbitrarily narrow. This proves the local fundamental-theorem step once additivity of the interval accumulations has been obtained by merging at the shared endpoint. It does not claim that arbitrary functions are differentiable or that finite samples alone certify continuity.

## Dependency audit

The finite conclusion is a deduction from explicit rules about comparisons and merged partitions. The precision conclusion is a deduction when a narrowing bound is supplied. Interpreting the resulting cut as a point of an already-given real continuum requires a construction or completeness of that continuum; naming the cut itself does not. The mathematical question is which obligations each application can discharge, not whether changing the syntax can erase them.

No combined Lean proof is claimed. The predecessor [cross-grid Lean theorem](CrossGridArea.lean) certifies a narrower integer-stock comparison. A useful next formal target is the abstract merge-to-cross-inequalities step, then separate length and accumulation instances.
