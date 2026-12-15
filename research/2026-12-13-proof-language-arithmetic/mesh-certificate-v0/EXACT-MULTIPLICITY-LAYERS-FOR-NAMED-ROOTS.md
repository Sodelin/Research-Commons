# Exact multiplicity layers for named roots

Every completed root of a nonzero rational polynomial belongs to exactly one position in its checked squarefree factor decomposition. The association concerns the same completed name, not a separate existence witness. Pairwise Bézout certificates forbid two positions from vanishing together. Conversely, for a known product zero, a shared rational observation certifies one coprime component away from zero; peeling it and recursing proves that one factor vanishes. This does not assume a classical zero test on arbitrary real numbers.

The label is the exponent of the factor's position in the checked recombination identity. A named root of label m remains a root of the suffix threshold polynomial after dropping the first k layers exactly when k<m. The executable ledger isolates each factor and counts its exact root classes on the closed interval; the weighted slots have one copy per unit of the layer label. This is not yet a formal identification with maximal linear-factor divisibility over a completed scalar field.

For (x−1)²(x+1)³ the actual computed basis normalizes to [1], [x−1], [x+1]. The verified weighted count is 2 if +1 belongs to the closed window, plus 3 if −1 belongs, including endpoint and point intervals. The generic program also returned the ledger [(1,0),(2,1),(3,1)] on [−2,2].

- [NamedMultiplicity2315](NamedMultiplicity2315.lean)
- [LayerNamedMultiplicity2315](LayerNamedMultiplicity2315.lean)
- [MultiplicityLedger2315](MultiplicityLedger2315.lean)
- [NamedRootLabels2315](NamedRootLabels2315.lean)
- [WeightedFixtureAudit2315](WeightedFixtureAudit2315.lean)

Lean 4.19.0 independently replayed all five files with exit 0. Main declarations use propext and Quot.sound without Classical.choice, sorryAx or a native decision axiom.
