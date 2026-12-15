# Passive points, changing chains, and complete readouts

Lean 4.19.0 checkpoint, 2026-12-15 02:55 UTC. Four source modules independently compiled, with 32 printed declarations reporting no axiom dependencies.

## A point determined by reports alone

[SpikeWire.lean](SpikeWire.lean) constructs a represented point and verified approximation tape directly from an indexed stream of flagged rational lower and upper reports. The intrinsic conditions are that each side starts, lower and upper reports never cross, and every separated rational bracket eventually has a report that improves one of its endpoints. The point is not an input. [SpikePassive.lean](SpikePassive.lean) proves exact acceptance and uniqueness in terms of strict rational comparisons, and shows equivalence of these passive reports and the active comparison interface. Equality reports and silence at unused indices are allowed. The executable compiler can reread entries; it is not yet a single-pass consumer. The binary-step left derivative still has the exact computational LPO cost on this class.

## A different proof chain at each accuracy

[SpikeRoute.lean](SpikeRoute.lean) proves that a finite certified route whose total bill is strictly below a target brings all sufficiently late independent mesh readings within that target of a Cauchy terminal graph. Arbitrarily small end-to-end bills therefore recover integrability and the primitive's increment on represented positive subwindows. The route length and intermediate graphs can change with the requested accuracy, and no individual hop has to approach zero. The endpoint conditions retain rich tags and local secant certificates; the proof uses a single sum and does not multiply the error by route length.

## Full residue reports for the same number of reads

[PowerVector.lean](PowerVector.lean) returns every ordered comparison verdict, including duplicates, with the same exact physical-bit read cost as their conjunction. The general proof needs no decidable equality or finiteness for the output type, but the selected support must determine the complete output. The result applies to independently selectable physical bits and does not bound decoder runtime.

[Independent Lean replay](PASSIVE-POINTS-CHANGING-CHAINS-AND-COMPLETE-READOUTS-REPLAY.txt).
