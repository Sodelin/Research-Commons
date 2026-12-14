# Integral cuts for moving endpoint names

For two Cauchy endpoint names and a bounded density on the working interval, choose nothing globally: admit all rational endpoint pairs and each fixed-window reading with a certificate of its own absolute accuracy. Each admitted fixed rational window still needs a supplied Cauchy integral; this is derived in the global Lipschitz and pointwise-supply instance. No uniform inner-table cutoff across the windows is assumed.

A difference between two moving output readings implies a quantified discrepancy between some pair of their endpoints. This proves the moving output Cauchy and invariant under replacing either endpoint by an equivalent name. Even if finite samples appear in reverse order, the sorted construction yields the correct limiting endpoint names when the intended endpoints are ordered. It thus permits equal endpoints without assuming that the original samples ever appear in order. This packet does not yet identify the sorted zero-width limit, prove oriented additivity for all named real triples, or prove the real FTC.

The audit checks why fixed-window convergence alone does not justify a common raw-table cutoff, and why one passing diagonal does not control all admitted readings.

Stock Lean 4.19.0: the guarded convergence, moving-window envelope, ordering and supply, and name equivalence probes have no printed axioms. Cauchy-to-cut packaging reports `propext` and `Quot.sound`, not Choice or `sorryAx`.

Replay after [Cauchy graph transport](CAUCHY-GRAPH-ENDPOINTS.md): [MovingNames.lean](MovingNames.lean), [MovingWindow.lean](MovingWindow.lean), [OrderedNames.lean](OrderedNames.lean), [CompletedMovingWindow.lean](CompletedMovingWindow.lean), [SortedEndpointNames.lean](SortedEndpointNames.lean), [SortedMovingCut.lean](SortedMovingCut.lean), [MovingAudit.lean](MovingAudit.lean).
