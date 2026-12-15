# Executable low-degree root-panel producers

The compiler now generates exact finite panels for arbitrary raw affine rows that normalize to degree one. Denominator sign, trailing zeros and rational aliases do not change the result. The candidate is the exact rational root, and its membership in the original closed window decides whether the count is zero or one. Rational read equivalence transports a whole finite panel, its seams, and its count, not just one root witness.

A nonzero constant gets an empty panel. The zero polynomial gets one root on a point interval, even with different endpoint encodings; on an interval of positive width, the zero polynomial cannot have a finite isolated-root panel. These cases are computed separately instead of returning a bogus finite count.

For genuine quadratics, each closed wing of the exact rational vertex is strictly monotone, even though the derivative is zero at the vertex. A general local-uniqueness compiler turns an existing certified decision into an empty or singleton panel. The two wings already compose into an executable panel when the in-window vertex reads nonzero. For discriminant zero, the exact rational factor and the rational vertex root are checked; this pass does not yet close the arbitrary completed-root classification at such a vertex.

- [AffineRootPanel2240](AffineRootPanel2240.lean)
- [RootPanelRecode2240](RootPanelRecode2240.lean)
- [ConstantRootPanel2240](ConstantRootPanel2240.lean)
- [QuadraticVertexMonotone2240](QuadraticVertexMonotone2240.lean)
- [DoubleRootAudit2240](DoubleRootAudit2240.lean)
- [UniqueCellProducer2240](UniqueCellProducer2240.lean)

Lean 4.19.0 independently checked all six files with exit 0. Main declarations use propext and Quot.sound, not Classical.choice or sorryAx. This is a producer for the stated input classes, not yet a producer for every polynomial.
