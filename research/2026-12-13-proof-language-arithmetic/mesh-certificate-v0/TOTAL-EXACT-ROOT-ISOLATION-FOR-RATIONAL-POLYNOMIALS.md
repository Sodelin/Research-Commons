# Total exact root isolation for rational polynomials

Lean now verifies a total compiler for every finite rational polynomial on every nonempty closed rational interval. A nonzero polynomial yields a finite panel whose counted slots correspond bijectively to all distinct completed real-root classes in the interval. The compiler separately handles the zero polynomial: on a positive-width interval every centered name is a root and no finite isolated panel is possible; on a point interval there is exactly one root class. The count is of distinct roots, not algebraic multiplicities.

Squarefree support preserves the original root classes. Its Bézout certificate yields a signed value or derivative margin at the rational left endpoint of a cell. At a computable rational width, the polynomial's coefficient-derived modulus carries that margin over the entire cell. An exact dyadic width theorem guarantees that all leaves at the explicit logarithmic depth are narrow enough. The existing hybrid compiler then certifies cells, preserves the roots at shared seams exactly once, and transports the panel back to the original row. No critical-point coordinates, compactness theorem, or classical choice is used. The adaptive search can still accept earlier Bernstein tests; its totality proof does not require those optional tests to pass.

A separate Bernstein lemma shows positive transported controls at a computable dyadic depth from a signed endpoint margin. It does not equate those controls with freshly recompiled local controls; the total compiler uses the rational modulus route for guaranteed coverage.

- [BezoutPairedCell2310](BezoutPairedCell2310.lean)
- [DyadicFrontierWidth2310](DyadicFrontierWidth2310.lean)
- [BernsteinPathMargin2310](BernsteinPathMargin2310.lean)
- [HybridFrontierDepth2310](HybridFrontierDepth2310.lean)
- [GeneratedRootCoverage2310](GeneratedRootCoverage2310.lean)

Lean 4.19.0 independently replayed all five files with exit 0. The compiler and exactness theorems use propext and Quot.sound, with no Classical.choice, sorryAx or native-decision axiom. The total executable was also run on a cubic, its square, and the zero polynomial on a nondegenerate interval and on a singleton. These examples are runtime checks; the arbitrary-degree guarantee is theorem-level. The algorithm is fully checked for correctness and termination, not established to be fast at all inputs or novel as real-root isolation.
