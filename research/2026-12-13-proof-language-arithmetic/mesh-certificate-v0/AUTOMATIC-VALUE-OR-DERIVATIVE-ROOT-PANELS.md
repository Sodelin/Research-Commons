# Automatic value-or-derivative root panels

The search now generates its own rational subdivisions. Each accepted cell has either a Bernstein guard excluding roots of the polynomial or a Bernstein guard on its exact derivative certifying strict monotonicity. The panel merges shared rational roots without counting them twice. Soundness holds at any degree whenever the search succeeds. A certified fixed frontier implies adaptive success at that depth; if the budget runs out, the result is no certificate, not zero roots.

Lean kernel-checked exactly three completed root classes for x³−2x+1 on [−2,2], without supplied cuts or naming its irrational turning points. The cubic specialization automatically generates seven leaves at depth five, and the general paired-Bernstein version also certifies three. The squared polynomial still returns exactly three: squarefree support removes the even factors, and a verified transport preserves the panel for the original row.

The all-degree strict-derivative increment bridge and the pointwise Bézout value-or-derivative margin are also checked. Establishing a single finite whole-cell Bernstein frontier from those paired pointwise margins is a separate remaining obligation. No all-input termination or algorithmic novelty is claimed.

- [HybridRootChain2305](HybridRootChain2305.lean)
- [CubicHybridSearch2305](CubicHybridSearch2305.lean)
- [SevenLeafFixture2305](SevenLeafFixture2305.lean)
- [BezoutPairedMargin2305](BezoutPairedMargin2305.lean)
- [DerivativeGuardMonotone2305](DerivativeGuardMonotone2305.lean)
- [PairedBernsteinSearch2305](PairedBernsteinSearch2305.lean)

Lean 4.19.0 independently replayed the six files with exit 0. The automatic fixture checks and main declarations use only propext and Quot.sound, without Classical.choice, sorryAx or a native-decision axiom.
