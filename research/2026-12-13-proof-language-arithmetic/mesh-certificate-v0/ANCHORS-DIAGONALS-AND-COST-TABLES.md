# Equivalent names, failed diagonal, and interval cost tables

December 15, 2026, 10:50 UTC pass. These are distinct checked results.

- [RelaxedNameTransport1050.lean](RelaxedNameTransport1050.lean): an anchored observation at twice the requested precision transports to an agreeing name when the original name is supplied. A sufficiently late completed reading literally reappears in the other completion, without changing its value or endpoint witnesses. Two supplied pointwise-agreeing families therefore have the same strict cuts, with no graph, density, or calculus premise. One completion being Cauchy and the appropriate supplied refinement also suffices for mutual agreement.
- [NaiveNamedDiagonal.lean](NaiveNamedDiagonal.lean): on the actual zero graph, every fixed local span has the correct eventually zero name, invariant under rational recoding. Yet using the same stage for endpoint probes and local readings admits both zero and one at *every* stage at the represented span from zero to one, and is not Cauchy.
- [LedgerPanelCompletion.lean](LedgerPanelCompletion.lean): when one projection is Cauchy, uniformly shrinking signed route residuals on all late paired observations yield agreement with the adjusted other projection. Supply on the first gives supply, convergence, and the same strict cuts on the second. The converse assumes linked reachability on each actual paired observation. Isolated good pairs do not verify the uniform premise.
- [SpikeCutoffCostTable.lean](SpikeCutoffCostTable.lean): materialized interval-length rows reuse child costs. Every in-bounds cell equals the globally optimal weighted cost over the already verified threshold-tree class, for all nonnegative integer weights. Tree reconstruction and runtime bounds are not yet proved.

All 24 named probes reproduced in Lean 4.19.0 without axiom dependencies. This does not assert an assumption-free foundation, arbitrary FTC, or general continuous-contour theory.
