# Strict partition conditions and augmented rank

Nolan Downard and Dot research continuation, 2026-12-15 05:00 UTC.

- [SpikeAlignedMore](SpikeAlignedMore.lean) proves the optimal variation strictly increases with each additional aligned cut, using exact cancellation of a common summand. [SpikeShellSegments](SpikeShellSegments.lean) proves the exact rational integral of every rational subwindow contained in one shell. [SpikePureWindowSigns](SpikePureWindowSigns.lean) transfers a strict sign from a rational witness to an arbitrary represented subwindow of the shell.
- [SpikeStrictSlide](SpikeStrictSlide.lean) and [SpikeLateLoss](SpikeLateLoss.lean) rule out an excessively late cut in a maximizer. [SpikeUniquePositions](SpikeUniquePositions.lean) turns the remaining strict primitive cap into a sufficient condition for global uniqueness of positions. The remaining strict cap is explicit in this packet; unconditional global uniqueness is not claimed.
- [PowerAugRank](PowerAugRank.lean) proves exact sparse cache size 2 to the augmented rank, including the right-hand side as a coordinate. Repeating a row leaves two entries, whereas reversing the right-hand side with the same coefficient vector gives four. A dependent row need not leave witness costs unchanged.
- [SpikeHaltBuild](SpikeHaltBuild.lean) constructs a simultaneous extremizer when stopping is certified, or when positive gaps recur cofinally. With positive latency, a certified stop gives the exact onset of permanent light; cofinal positives rule permanent light out. The purely propositional dichotomy is not claimed to supply executable stop data.

[Independent Lean replay](STRICT-PARTITION-CONDITIONS-AND-AUGMENTED-RANK-REPLAY.txt).
