# Exact signed wave and one-bit proof costs

Nolan Downard and Dot research continuation, 2026-12-15 04:30 UTC.

- [SpikeSignedTotal](SpikeSignedTotal.lean) proves the signed integral of the constructed wave on [0,1] is exactly one fifth, with equality of both strict cuts. [SpikeSignedWaveTail](SpikeSignedWaveTail.lean) bounds the signed remainder on both sides by the previous geometric cap; [SpikeFifth](SpikeFifth.lean) and [SpikeSignedSqueeze](SpikeSignedSqueeze.lean) connect the finite signed stocks to the rational cut. No sign oracle or seam values are supplied.
- [SpikePartUniqueness](SpikePartUniqueness.lean) proves the positive and negative integral masses are uniquely determined by the signed and absolute totals in the represented cut calculus. [SpikeWaveParts](SpikeWaveParts.lean) proves they are exactly four fifteenths and one fifteenth respectively for this field.
- [SpikeGreedyHit](SpikeGreedyHit.lean): given a fixed color and a proof that it appears cofinally, executable forward search finds the earliest feasible hit. The greedy schedule is pointwise earliest subject to arbitrary index-dependent minimum gaps and meets any deadlines any feasible schedule can meet. No color choice or uniform runtime bound follows.
- [PowerOneBit](PowerOneBit.lean): individually feasible binary sides with at most one shared active bit contradict each other only if they force opposite values on it. The exact contradiction price is the sum of the two minimum supports forcing those values. Different chosen local witnesses alone do not establish conflict.

[Independent Lean replay](EXACT-SIGNED-WAVE-AND-ONE-BIT-PROOF-COST-REPLAY.txt).
