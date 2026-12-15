# Global adaptive tests, finite attainment, and minimal parity

Nolan Downard and Dot research continuation, 2026-12-15 04:00 UTC.

- [SpikeFair](SpikeFair.lean): universal recovery is equivalent to every simulated wire eventually visiting each challenged address or observing a separating row for each rational gap. The quantifier covers all simulated wires, not just accepted inputs.
- [SpikeBeacon](SpikeBeacon.lean): it suffices and is necessary to test wires with a single separating address at an exact rational tie and no other separators. Even the upper comparison alone suffices on this test class. Nonseparating rows are not required to have a canonical shape.
- [SpikeAttain](SpikeAttain.lean): exact attainment by a finite partition is equivalent to local attainment on every leaf. Strict deficit is equivalent to some leaf with both signed residuals strictly positive. This does not decide a real sign or claim existence of an attaining finite partition.
- [PowerRank](PowerRank.lean): a feasible parity basis has minimum equation count even among replacement systems using new rows on the same physical bits. Equivalent feasible presentations have the same minimum, at most the bit width. This is an equation count, not a runtime bound.

[Independent Lean replay](GLOBAL-ADAPTIVE-TEST-FINITE-ATTAINMENT-AND-MINIMAL-PARITY-REPLAY.txt). These are scoped results under their respective definitions and hypotheses, not general analysis or RH.
