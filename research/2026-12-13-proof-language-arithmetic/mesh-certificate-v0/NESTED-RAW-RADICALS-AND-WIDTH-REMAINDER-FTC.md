# Nested raw radicals and width-remainder FTC

**2026-12-15 14:35 UTC.** Independent Lean 4.19.0 replay exited 0; all 27 named axiom probes are clean.

- [Nested raw radicals](MasonRawNestedRadicals1435.lean): for every live integer coefficient row, the next actual squarefree quotient divides the previous actual squarefree quotient with an explicit nonzero stock. The [Yun tangent rule](MasonYunTangent1435.lean) iterates until the formal derivative of the computed gcd is a nonzero constant, producing a power-divisibility certificate. [Squarefree splitting](MasonSquarefreeSplit1435.lean) then removes the power. No factor roster or integer-polynomial divisibility without stock is assumed.
- [Strip report](MasonRawStripReport1435.lean) and [raw Mason product](MasonRawRadical1435.lean): the executable single-row report carries exact recombination, squarefree layers, and a scale-invariant degree signature. The three-row Mason checker retains precisely its existing numerical output and acceptance gates while certifying the squarefree pairwise-coprime quotients and their actual product degree. This is not integer abc or a new claim of polynomial Mason novelty.
- [Width-remainder reverse FTC](WidthRemainderFTC.lean): actual tagged cell areas can differ from represented primitive increments by at most local width times a common tolerance. Cofinal witnesses yield exact represented increments; the local criterion needs no common sampler. This retains integrability and the stated local remainder premises, not unrestricted classical reverse FTC.

```text
a343f05c03b3a7063a7f38656fb1c3ca51af5c21a79f9f1f535893427d760d7f  MasonRawStripReport1435.lean
810ef514a9e3e2859a4209e1b145770e0e40d70f013da19443bc47b6adc07aa8  MasonRawRadical1435.lean
0669df9855b8d9e9a38493df1856ef3f44f9bef38febaf4a9459d3396725240d  MasonSquarefreeSplit1435.lean
0c1e5758dfc6c1d07aeec51a10f2956516748bcbcf23e8b2030db988ea3acefa  MasonYunTangent1435.lean
80fd69c6c0a12edef29ce0a229d8147f96428fc8b782b442d28e465e24429995  MasonRawNestedRadicals1435.lean
8d1fde0900cb781489c130db7bb63756089348613470cc2833e60d58fc68be93  WidthRemainderFTC.lean
```
