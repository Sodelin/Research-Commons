# Side-witness cost, geometric exceptions, and query saturation

Lean 4.19.0 checkpoint, 2026-12-15 02:20 UTC. These are scoped deductions, not a claim that the full analysis corpus has no axioms.

## A side witness carries real information

[SpikeBinary.lean](SpikeBinary.lean) supplies a bounded monotone step with no reading at its jump. For any represented interior center, the left derivative of its integral exists exactly when strict positivity of the center is decided. [SpikeSignal.lean](SpikeSignal.lean) maps a stream of decidable events to such a center. Existence for all these signal-generated centers is equivalent to the limited principle of omniscience (a hit exists, or none does); with the double-negated promise that a hit exists, the corresponding cost is Markov's principle. The unrestricted theorem for arbitrary centers implies the stream principle; the converse is not claimed. These principles are conclusions of equivalence/implication statements, not axioms imported by these proofs.

## When the adaptive advantage reaches its cap

[PowerSaturation.lean](PowerSaturation.lean) proves that if a correct adaptive tree of budget d attains the maximal fixed-read gap, its branches are full to depth d and it never reuses a query coordinate anywhere in the tree. Each queried coordinate can be forced by opposing rows that agree at every other queried coordinate. At matching total width these singleton conflicts also characterize saturation, given the adaptive budget; larger width can contain proxy coordinates and the converse is not asserted.

## Non-fading exceptions can be geometrically cheap

[SpikeStrips.lean](SpikeStrips.lean) and [SpikeStripTrace.lean](SpikeStripTrace.lean) bound the total charge across a partition by telescoping clipped widths. Several cells touching one band cannot spend its width several times. [SpikeStripFTC.lean](SpikeStripFTC.lean) derives ordinary integrability and exact endpoint change from local primitive secant certificates and rich tags when, at every accuracy, the unmatched readings are covered by finitely many explicit buffered rational bands with sufficiently small total height times width. Bounds need not fade pointwise and no enumeration of exceptional sites is needed. The band witnesses, local certificates and rich tag supply are explicit premises; no automatic construction of covers or arbitrary derivative recovery is claimed.

[Independent Lean replay](SIDE-WITNESS-COST-AND-GEOMETRIC-EXCEPTIONS-REPLAY.txt): six source modules, 42 printed declarations with no reported axiom dependencies.
