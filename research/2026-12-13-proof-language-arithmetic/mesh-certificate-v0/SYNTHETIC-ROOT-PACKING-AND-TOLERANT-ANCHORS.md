# Executable synthetic division and joining root certificates

December 15, 2026, 11:50 UTC pass.

- [MasonListDegree.lean](MasonListDegree.lean): executable degree scan ignores trailing zeros and agrees with the highest nonzero coefficient predicate. The concrete list derivative implements the ordinary integer coefficient derivative and its exact positive-degree drop.
- [IntegerSyntheticFactor1150.lean](IntegerSyntheticFactor1150.lean): executable Horner division by (x-r) produces the integer coefficient quotient and remainder. Exact evaluation identity holds at every integer argument; zero remainder gives a factor witness without a factorization oracle. The double-root fixture divides twice and leaves the constant 1.
- [IntegerDistinctRootPack1150.lean](IntegerDistinctRootPack1150.lean): removing one linear factor preserves every other distinct witnessed integer root in the quotient. For an arbitrary finite pairwise-distinct root roster, the executable repeated quotient gives their simultaneous product evaluation identity. A nonzero evaluation proves the root count is at most any certified degree cap, even when the input has trailing zeros. This theorem covers distinct integer roots with one factor per row, not repeated multiplicity packing across arbitrary fields or the full polynomial abc inequality.
- [MasonCoprimePacking.lean](MasonCoprimePacking.lean): explicit convolution cofactors join and split arbitrary finite trees of supplied polynomial Bézout certificates under stated algebra laws. This is separate from discovering Bézout certificates or factoring unknown polynomials.
- [LedgerNormalizedTree.lean](LedgerNormalizedTree.lean): a legal normalized native splice tree has the exact ordered fold of its original leaf readouts, independent of legal rebracketing. Normalized leaf preparation accepts positive-cell tag support without obligations for deleted zero cells.
- [TolerantAnchorRecovery.lean](TolerantAnchorRecovery.lean): for integrable input graphs and dense rational test endpoints, prefix agreement at tolerance (1/(128j)) implies agreement at (1/j) on each fixed represented span. Cutoffs need not agree between prefixes or queries. The factor is explicit and conservative, not sharp.

Lean 4.19.0 independently reproduced 33 named probes with no axiom dependencies.
