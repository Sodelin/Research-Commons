# Execute a refinement of the same named root

An oriented squarefree-support sign bracket now gives **one** centered name for a root of the original polynomial and a deterministic common-stock path containing every late reading of that same name. This is stronger than proving unrelated root existence anew in each retained bracket. The executable sweep keeps one cell and one counter; its verified refinement count doubles the shared denominator per step, without constructing a whole mesh. At each specified reciprocal tolerance the finite sweep reaches a narrower cell, with all sufficiently late readings of the same root inside it. The runtime refinements use a single midpoint sign evaluation per step.

The two-root example certifies distinct names, not just two labels. At 12 refinements the left and right brackets are [1199,1200]/8192 and [6992,6993]/8192. Feeding the left bracket the wrong orientation does not preserve opposite signs, so the orientation check is a real premise. The initial sign bracket may be supplied by the earlier sparse detector; the theorem does not claim an all-root census or absence of roots after a detector miss.

- [Disjoint brackets yield distinct names](DistinctNamedBrackets2220.lean)
- [Tail-recursive constant-state sweep and exact integer Horner](CachedStockSweep2220.lean)
- [Persistent original-root name on the squarefree path](SupportTrackedRoot2220.lean)
- [Orientation, width, and exact fixture](StockTrackerAudit2220.lean)
- [Executable refinement tied to one original named root at every target tolerance](ExecutableNamedRefinement2220.lean)

Lean 4.19 independent replay exited 0 for all five modules; main declarations depend on propext and Quot.sound, without Classical.choice or sorryAx.
