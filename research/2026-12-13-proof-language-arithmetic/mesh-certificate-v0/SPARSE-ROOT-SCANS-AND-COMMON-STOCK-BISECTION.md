# Sparse root scans and common-stock bisection

The verified controller now tries an arbitrary finite list of in-window rational samples and then a midpoint scan at a supplied depth, using squarefree support. A hit certifies an actual centered root of the original polynomial, not just of its support or just an unchecked sign change. The midpoint scan reads each visited midpoint once and reuses it for both children. A miss remains inconclusive; the exact fallback uses the same already-computed basis.

The polynomial 1−8x+8x² has positive values at both ends of [0,1]; a midpoint sample exposes a sign reversal. Lean also verifies separate completed roots in [0,1/4] and [3/4,1] and proves that neither can be rational. Squared variants exercise even roots where raw sign tests can fail. These are detection tests, not a complete root census.

A separate exact tracking proof uses a single shared denominator for each cell. It doubles at each step and the numerator width stays fixed, rather than multiplying the two stored endpoint denominators. It independently constructs a centered named root from a sign bracket. This tracker is not yet substituted for the controller's cached sample grid.

- [Arbitrary finite sample list](SupportSampleList2215.lean)
- [Cached midpoint scan with original-root certificates](SupportMidpointFast2215.lean)
- [Integrated sparse exact controller](SparsePolynomialController2215.lean)
- [Two irrational roots and squared-row regressions](TwoIrrationalFixture2215.lean)
- [Exact common-stock sign bracket tracker](CommonStockBracket2215.lean)

Lean 4.19 independent replay exited 0 on all five modules. Main declarations use propext and Quot.sound without Classical.choice or sorryAx.
