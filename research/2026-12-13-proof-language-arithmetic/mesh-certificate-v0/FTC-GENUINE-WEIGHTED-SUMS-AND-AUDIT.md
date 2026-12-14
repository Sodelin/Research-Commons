# Actual completed-tag sums and verification separate from production
2026-12-14 13:35 UTC · Nolan Downard research program

- [WeightedGauge.lean](WeightedGauge.lean) certifies genuine weighted sums: each completed tag has a supplied Cauchy ordinate, each leaf uses a sufficiently late rational reading of that ordinate, and widths weight those readings before they are combined. This is a supplied Cauchy subfamily of the certified enclosure reports, with the same strict endpoint-increment cuts. In the production theorem, the pointwise derivative, rational primitive supply and binary bar furnish arbitrarily narrow ledgers. No derivative continuity is required.
- [LedgerAudit.lean](LedgerAudit.lean) and [WeightedAudit.lean](WeightedAudit.lean) separate verification from production. Once arbitrarily narrow valid ledgers and primitive readings are supplied, the actual weighted results and endpoint increment have both the same strict cuts and Cauchy coherence. No separate derivative, endpoint Cauchy, or compactness hypothesis in this verifier. Ledger validity still uses primitive-specific chart checks.
- [GaugeComparison.lean](GaugeComparison.lean) compares independently charted primitives on a common partition constructed from intersected neighborhoods. If the first assigned slope is below the second at every completed tag (for all supplied Cauchy assigned pairs), the first increment is below the second. For semantically single-valued equal assignments, the two primitive increments have identical strict cuts. This is independence of the resulting increment among eligible primitives, not a primitive-free definition of ledger admission.
- [FlatGauge.lean](FlatGauge.lean) proves the inclusion of weighted sums in enclosure reports is strict at every precision: on a flat half-unit interval actual sums are zero, yet a valid interval report can be strictly positive. Equality of limits is not equality of the two report types.

Next: define the integral's strict cuts using only derivative assignments and admissible fine partitions, and compare to these primitive-specific certificates. Ordinary global-mesh Riemann and Lebesgue claims remain separate.

Independent Lean 4.19.0 replay (6caaee842e94), exit zero. All 24 displayed axiom probes are clear. The stated hypotheses remain necessary inputs to these proofs.
- GaugeComparison.lean: `44dd85525b3967263136efd9f9eb079261d3fe5a84127431ba538eedbf4000d0`
- LedgerAudit.lean: `14fd7ae6ab76772092e31e64f763ecc445d4cce278e2d1ec88be28d9f73df883`
- WeightedGauge.lean: `8a5a28c1b8a1eb20a9c5f291b2fe6cee19f63393472dc3dbf7017f05d178ef08`
- WeightedAudit.lean: `00cade387aaaa88f470de7b0c0bdef2b978983c26694f1d8ff7dae69591d1b54`
- FlatGauge.lean: `08fd56c2622da7760c666a9b637e506160b655f2b8ad96d4fc1c5b6c96fefad3`
