# Exact census of two irrational named roots

On the closed interval [0,1], Lean proves that the row for 1−8x+8x² has exactly two distinct completed roots up to agreement, with one each on [0,1/4] and [3/4,1]. Every completed root agrees with one of these two, and neither agrees with any rational constant. The middle strip [1/4,3/4] has the sharp rational bound f(x)≤−1/2, certified by degree-two Bernstein controls without subdivision. Irrationality follows by parity descent, not a fixed search.

For any finite raw row, the same centered name has the same polynomial value when the rational window is changed to a contained window that still contains the name. A rational separator at which the read is nonzero locates each completed root strictly to one side. More generally, a uniform nonzero margin over a closed strip locates a completed root strictly outside it. The census interface also handles a ruled-out middle strip using nonzero endpoints and a proof of no middle root. This separates exclusion, coverage, local uniqueness and distinctness, rather than equating a sign change with a root count.

- [NamedRootWindow2230](NamedRootWindow2230.lean)
- [NamedRootLocation2230](NamedRootLocation2230.lean)
- [QuadraticMiddle2230](QuadraticMiddle2230.lean)
- [QuadraticIrrationalAudit2230](QuadraticIrrationalAudit2230.lean)
- [QuadraticRootCensus2230](QuadraticRootCensus2230.lean)

Lean 4.19.0 independently replayed all five files with exit 0. The main census and general interfaces use propext and Quot.sound, not Classical.choice or sorryAx. This is not yet a census algorithm for arbitrary polynomials.
