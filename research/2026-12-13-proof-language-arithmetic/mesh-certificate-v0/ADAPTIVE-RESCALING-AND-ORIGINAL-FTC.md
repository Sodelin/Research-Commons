# Signed Bernstein search across equivalent presentations

Lean 4.19 independently replayed the four modules below. Each accepted candidate yields ordinary quotient FTC for the **original** row and arbitrary numerator coefficients, not just for its alternate encoding. The candidate list varies the equivalent row, positive integer reserve, and depth. Each candidate uses the derived upper cap and is tested for both signs. Success is equivalent to one supplied candidate passing, not to general nonvanishing.

- [RawRowScale2115.lean](RawRowScale2115.lean): every positive common integer scaling preserves exact rational readout, zero, and positive separation.
- [CompactGuardAlias2115.lean](CompactGuardAlias2115.lean): a successful signed check transports the lower separation guarantee to any exact readout alias on the original quotient.
- [AdaptiveReserve2115.lean](AdaptiveReserve2115.lean): executable finite candidate search, exact success criterion, and a constructor discharging the alias evidence from a positive stock scale.
- [DyadicRescaleAudit2115.lean](DyadicRescaleAudit2115.lean): the formerly rejected positive quadratic passes at depth 3 after common scaling by 2, with reciprocal bound 12. At scale 8, reserve 5 passes at depth 4 with reciprocal bound 10. The witness at x=5/14 excludes reserve 6 or larger at that scale at every depth and certifies the optimal integer reciprocal bound.

Kernel dependencies for the central soundness and transport results: `propext` and `Quot.sound`; no `Classical.choice` or `sorryAx`. No general termination or all-positive completeness is claimed. Next: prove a fixed-depth scale elimination theorem directly on the subdivision controls, including the bridge from the raw compiler.
