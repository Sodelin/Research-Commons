# Exact geometric deficit and matching syndromes

Nolan Downard and Dot research continuation, 2026-12-15 04:35 UTC.

- [SpikeAlignedDeficit](SpikeAlignedDeficit.lean): when the first n dyadic shells are represented as individual cells and the remaining prefix as one cell, the gap from full variation is exactly 2/(15·4^n). Each additional aligned cut divides that gap by four. [SpikeCoarseVariation](SpikeCoarseVariation.lean) checks the one-cell initial case. The theorem does not say these partitions are optimal among all partitions with the same number of cells.
- [SpikeWaveRemainder](SpikeWaveRemainder.lean) and [SpikeRemainderNorm](SpikeRemainderNorm.lean) derive exact rational signed and absolute tails, with endpoints fixed by the dyadic site. [SpikeAlignedShells](SpikeAlignedShells.lean) proves each isolated shell attains its local variation; [SpikeDefectSplice](SpikeDefectSplice.lean) transports an exact defect across a seam whose adjoining piece attains locally, with associativity of represented cut addition independently checked.
- [SpikeWindowHit](SpikeWindowHit.lean) gives an exact finite window interface to greedy hit search. The window latency bound is attained at a single hit, even under a global uniform-window promise. The repeated scheduling bound is verified but not proved sharp.
- [PowerSyndrome](PowerSyndrome.lean) gives exact original-row contradiction budgets for any separator width: local XOR masks of combined cost within budget must have identical coefficient vectors and opposite right-hand sides. Empty local masks cover a one-sided inconsistency. The result does not implement global minimization.

[Independent Lean replay](EXACT-GEOMETRIC-DEFICIT-AND-MATCHING-SYNDROMES-REPLAY.txt).
