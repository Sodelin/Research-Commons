# Strict comparison tapes, weighted covers, and shared wiring

Lean 4.19.0 checkpoint, 2026-12-15 02:35 UTC.

## Strict comparisons give executable approximants

[SpikeLocator.lean](SpikeLocator.lean) and [SpikeExtract.lean](SpikeExtract.lean) replace announced precision with verified computational recognizers for both strict rational comparisons. Interleaved search finds a valid side for every tested ordered rational pair; an executable interval walk turns those choices and an initial rational bracket into a regular approximation tape. A tape also supplies the two recognizers. Derivative existence for the binary step in the resulting class has exactly the computational LPO cost. The executable extractor still takes an initial bracket explicitly; existence of a tape can use inhabited bounds inside a proposition.

## Different exceptional groups can have different heights

[SpikeWeights.lean](SpikeWeights.lean) uses separate height caps for finitely many early exceptional blocks and independently paid finite residual bands at each precision. A specialization pays one closed band for the entire tail at the requested tolerance. With cheap early blocks, rich tags, and the shared primitive's local secant certificates, the result yields ordinary integrability and exact endpoint change. It does not assume one predetermined common height cap. [SpikeCeiling.lean](SpikeCeiling.lean) proves that a single cap can instead be derived from one coarse cover and imposed at every precision without changing the intervals or raising the total cover cost. A multivalued baseline is allowed: at an over-tall contact, the proof can switch to a nearer witness from the coarse receipt.

## Exact query cost is measured on physical inputs

[PowerWiring.lean](PowerWiring.lean) aggregates repeat references to the same Boolean coordinate before testing divisibility. The worst-case adaptive or fixed read cost is the number of physical aggregate weights not divisible by the divisor. Grouping that preserves the selected total preserves its value on every input; even preserving only the divisibility verdict preserves the read cost. Three copies referencing the same unit-weight inputs cost no reads modulo three, though a single copy depends on every input bit. This is an exact read count on independent physical bits, not a runtime comparison.

Five modules were independently compiled; all 29 printed declarations report no axiom dependencies. [Replay](STRICT-COMPARISON-TAPES-WEIGHTED-COVERS-AND-SHARED-WIRING-REPLAY.txt).
