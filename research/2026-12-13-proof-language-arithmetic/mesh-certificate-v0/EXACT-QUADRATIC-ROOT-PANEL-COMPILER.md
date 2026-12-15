# Exact quadratic root-panel compiler

For every raw rational-coefficient polynomial of exact degree two and every ordered closed rational window, the compiler now produces a verified panel of all completed real-root classes in that window, with count at most two. The proof concerns the original row; normalization and removal of leading-degree zero tails preserve degree and rational reads. The executable count uses exact coefficient, vertex and endpoint checks, not the old potentially huge sampling mesh. A root witness represented by a refining name is not a finite decimal approximation.

A zero discriminant takes a separate branch: there is a root exactly when the rational vertex lies in the window, and every completed root agrees with that vertex. The proof is a quantitative square bound: any rational apartness from the vertex forces an explicit nonzero value margin, so a completed zero cannot remain apart from it. This checks the endpoint cases without double counting a touching root. The panel counts distinct roots, not algebraic multiplicity.

For a nonzero discriminant, the vertex is not a root. If it falls inside the window, it separates two strictly monotone wings; if outside, the whole window lies in one wing. Endpoint zero or opposite endpoint signs produce a singleton on a wing. Matching nonzero signs give a uniform exclusion certificate there. Regressions verify zero roots, a repeated root exactly at a window endpoint, the same repeated root outside the window, and two distinct irrational roots.

- [DoubleRootCompleted2245](DoubleRootCompleted2245.lean)
- [QuadraticCanonical2245](QuadraticCanonical2245.lean)
- [DirectMonotoneCell2245](DirectMonotoneCell2245.lean)
- [QuadraticDispatch2245](QuadraticDispatch2245.lean)

Lean 4.19.0 independently replayed the four files with exit 0. All principal declarations rely on propext and Quot.sound, not Classical.choice or sorryAx. This closes the producer for degree two, not for arbitrary degree.
