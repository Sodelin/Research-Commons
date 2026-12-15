# Exact root counts from finite panel certificates

For any finite raw polynomial row, a supplied tree of isolated or root-free cells with nonzero separators induces a bijection between its counted leaves and all completed root classes, where equivalent names are identified by agreement. Every original root lands in a reported window, every reported root lifts to the original window, and distinct windows cannot report the same class. The count is zero exactly when there are no completed roots. Read the cardinality proof at `FiniteRootCardinality2235.exactStock`.

A split can use a single rational seam where the polynomial is nonzero: no positive-width root-free strip is necessary. The exact counterexample at a zero seam is 2x−1, whose root belongs to both adjacent closed windows; it cannot be assigned to either strict side. This is why omitting the nonzero check would allow double counting or a missed root.

- [ZeroSeamAudit2235](ZeroSeamAudit2235.lean)
- [NamedRootPanel2235](NamedRootPanel2235.lean)
- [NamedRootPointPanel2235](NamedRootPointPanel2235.lean)
- [FiniteRootCardinality2235](FiniteRootCardinality2235.lean)

Lean 4.19.0 independently replayed all four files with exit 0. Main declarations use propext and Quot.sound, not Classical.choice or sorryAx; representative existence uses finite induction. The theorem validates a supplied tree. It does not yet produce one for every nonzero polynomial or count multiplicity.
