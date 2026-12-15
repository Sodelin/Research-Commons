# Raw cofactor certificates and fine-grid generators

**2026-12-15 14:20 UTC.** Independent Lean 4.19.0 replay exited 0; all 21 named axiom probes are clean.

- [Raw cofactor certificates](MasonComputedCofactors1420.lean): whenever at least one of two raw rows is nonzero, canceling the actual computed common divisor yields two stock cofactors with an explicit scalar Bézout identity. This uses no roster. Applied to a row and its derivative, it does not alone show that the first reduced row is coprime to its own derivative.
- [One-hop test](MasonStripOneHop1420.lean): for any positive-degree raw row, a checked trace has exactly one hop if and only if the source is squarefree. Removing a nonzero constant by any exact stock-division certificate preserves squarefreeness. These statements do not infer first-quotient squarefreeness for arbitrary repeated input.
- [Multiplicity histogram](MasonMultiplicityHistogram1420.lean): in a certified roster, an actual emitted quotient's degree is the sum of the scanned degrees of entries whose exponents exceed that depth. Successive emitted degrees distinguish the degree mass at each exact multiplicity, not the count of irreducibles.
- [Fine-grid generators](FineGridIntegralGenerators.lean): one finite rational grid with exact agreement on every leaf at each positive fineness rank suffices for every rational interval comparison and then every represented directed overlap readout. The grids need not be nested; integrability of both original graphs is retained. Conversely all rational-cut agreement supplies such certificates using the existing ordinary mesh. No single finite grid is claimed sufficient for an unrestricted input.

```text
e0dba8c77c94296de89825f3370db0aec9e43d1abe2c3e5754b2e537f8fc3722  MasonStripOneHop1420.lean
56fcd382e9f05f550e44168aa7dfa54f5a35a868376df1c59164b8f7ea9b8dbe  MasonMultiplicityHistogram1420.lean
a59806655ce4b7b561b83a9c021be4ca2387dcd16559b48e83ec233c824f8a9d  MasonComputedCofactors1420.lean
a6047c6077c178258a641e1e0d013fb2a35a857880b4dafd0fef8baeedaafa7a  FineGridIntegralGenerators.lean
```
