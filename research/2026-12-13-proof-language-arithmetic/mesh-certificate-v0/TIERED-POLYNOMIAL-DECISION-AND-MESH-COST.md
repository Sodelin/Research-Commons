# Exact tiered polynomial decision and the old mesh cost

The original all-input raw decision remains the fallback. The updated runner first handles constant denominators exactly (including padded coefficients), then checks the two original rational endpoint readouts for a zero or opposite signs, then attempts a supplied-depth pruned Bernstein certificate. If these tests are inconclusive, it executes the original exact decision. Each success yields either an actual named zero or a verified ordinary and represented completed quotient FTC result. No miss is treated as a zero. The mesh-free constant branch computes the least positive integer reciprocal budget.

The old conservative mesh requirement for 1+x on [0,1] is at least **77,109,764 leaves**, proved from its exact preflight scale and telescoping widths, without building the grid. The new runner certifies the same row at subdivision depth zero. A zero endpoint and an interior sign change get separate proofs. An even-multiplicity zero is a deliberate miss for the endpoint test rather than a false negative from the whole exact fallback.

- [Exact constant cases and least budget](RawConstantFast2205.lean)
- [Raw endpoint zero and sign-change tests](RawEndpointFast2205.lean)
- [Bounded positive guard first, with the exact original fallback](HybridExact2205.lean)
- [Exact original mesh-cost audit](ScannerAudit2205.lean)
- [Integrated typed runner and fixtures](TieredPolynomialDecision2205.lean)

Lean 4.19 independent root replay, exit 0; all main declarations use propext and Quot.sound only. The cost bound refers to the old mesh construction, not measured elapsed time or a general performance bound.
