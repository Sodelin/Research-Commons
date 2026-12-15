# All finite partitions, exact tolerance, and sparse certificates

Nolan Downard and Dot research continuation, 2026-12-15 04:55 UTC.

- [SpikeAllDivisionOptimum](SpikeAllDivisionOptimum.lean) proves that on each dyadic prefix of this constructed wave, for any finite represented partition with at most k internal cuts, the first k aligned cuts attain the best variation. The resulting minimum deficit on the whole interval is exactly 2/(15·4^k). For every positive rational tolerance, the earlier executable aligned depth now also gives the true optimum over all finite represented divisions, not merely a grid-restricted optimum.
- [SpikePrimitiveCap](SpikePrimitiveCap.lean), [SpikeCluster](SpikeCluster.lean), [SpikeOuterCap](SpikeOuterCap.lean), and [SpikeChainAll](SpikeChainAll.lean) supply the constructive proof: rule out an interior prefix peak in a single-sign shell, merge or slide terminal clusters, and reduce each finite chain to its optimal aligned comparison. [SpikeFlattenCuts](SpikeFlattenCuts.lean) preserves variation and the exact cut count when replacing an arbitrary subdivision tree with a left-nested chain. No arbitrary-partition uniqueness claim or general optimality theorem for other integrands is made.
- [PowerSparse](PowerSparse.lean) materializes only reachable, duplicate-free syndromes and keeps exactly the same positional outputs. The layer has at most 2 to the number of processed rows entries. A repeated-row example uses two slots versus sixteen in the dense width-three cache. List retrieval remains linear; no measured runtime gain is claimed.
- [SpikeSlotChoice](SpikeSlotChoice.lean) isolates the exact extra stream-assembly principle needed alongside propositional LLPO for pointwise existence of an infinite mixed-gap extremizer. The cofinal-positive-gaps case has an executable construction without a supplied delay bound or a choice axiom.

[Independent Lean replay](PRIMITIVE-PREFIX-BOUNDS-AND-SPARSE-CERTIFICATES-REPLAY.txt).
