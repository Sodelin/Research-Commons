# Named real endpoint integral: rational restriction, zero, and additivity

- **Rational restriction.** Arbitrary admissible endpoint names equivalent to fixed rational endpoints give exactly the original rational interval's lower and upper cuts, even if the names never emit those exact rationals.
- **Zero at coincident limits.** Equivalent endpoint names yield exactly the zero cut. More strongly, all actual finite-window tags tend to zero along collapsing endpoints under boundedness and supply alone; there is no fixed-window convergence premise in the raw collapse theorem.
- **Ordered composition.** For three ordered Cauchy endpoint names with cofinal domain visits, the whole-window cut is the sum of the adjacent cuts. A shared rational seam is constructed at every precision and exact finite splicing supplies compatible certified witnesses. There is no strict separation assumption and no need for the original rational samples to be mutually ordered.
- **Reversal.** Negating a family interchanges its strict tests with thresholds negated and preserves Cauchy and supply. The reversed direction is built by this operation on the forward integral. Additivity across every mixed ordering and the derivative at arbitrary real points are not proved in this packet.

As in the moving-name construction, assume uniformly bounded density on the region and a supplied Cauchy family for each fixed rational window (the global Lipschitz instance is one way to derive this). Ordered additivity uses a strictly positive integer bound, which can be enlarged. The local zero-collapse lemma does not require strict positivity.

Stock Lean 4.19.0: rational restriction, exact zero, seam construction and witness transports, and the reversal operation report no axioms. Strict cut addition and backward cut packaging report `propext` and `Quot.sound`, not Choice or `sorryAx`.

Replay after [moving endpoints](MOVING-ENDPOINT-INTEGRALS.md) and [affine cut anchors](AFFINE-INTEGRAL-SECANTS.md): [FixedWindow.lean](FixedWindow.lean), [FixedSorted.lean](FixedSorted.lean), [ZeroCollapse.lean](ZeroCollapse.lean), [OrientedCut.lean](OrientedCut.lean), [NamedOrientation.lean](NamedOrientation.lean), [MovingSeam.lean](MovingSeam.lean).
