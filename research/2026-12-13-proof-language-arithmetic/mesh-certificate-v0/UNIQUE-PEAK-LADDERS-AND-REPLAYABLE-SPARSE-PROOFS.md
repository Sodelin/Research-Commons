# Unique peak ladders and replayable sparse proofs

Nolan Downard and Dot research continuation, 2026-12-15 05:05 UTC.

- [SpikeFullUnique](SpikeFullUnique.lean) and [SpikePositionsSuffice](SpikePositionsSuffice.lean): a represented finite partition of the constructed wave attains its fixed-budget maximum exactly when the ordered cuts are the consecutive dyadic seams. Changes of tree grouping or equivalent real representations do not count as different cut positions.
- [SpikePeakLadder](SpikePeakLadder.lean) generalizes the optimum and uniqueness proof to any ordinary Ready field with cofinal descending seams, strictly shrinking realized prefix magnitudes, homogeneous strictly signed subwindows, and the stipulated adjacent-norm identity for each shell. No dyadic spacing, pointwise derivative, or geometric rate is assumed. [SpikePeakGain](SpikePeakGain.lean) proves each added optimal cut contributes exactly twice the next seam magnitude, with strict diminishing returns, and instantiates the general construction with the original wave.
- [SpikeWaveSeamSplit](SpikeWaveSeamSplit.lean) and [SpikeSeamNoLimit](SpikeSeamNoLimit.lean): every neighborhood of an interior wave seam admits both distinct signed levels. The field has no single ordinate limit there under this language's limit interface. That is distinct from the earlier strict derivative theorem on open shells.
- [SpikeHorizon](SpikeHorizon.lean) constructs a worst-case mixed-gap witness using supplied finite proof horizons, without deciding stop versus live or pretending arbitrary silence proves a stop.
- [PowerReplay](PowerReplay.lean) verifies sparse parity-layer receipts by local key growth and two predecessor lookups rather than rebuilding or enumerating all masks. Accepted receipts recover exact positional choices and the layer-entry budget. This is an entry count, not a runtime measurement.

[Independent Lean replay](UNIQUE-PEAK-LADDERS-AND-REPLAYABLE-SPARSE-PROOFS-REPLAY.txt).
