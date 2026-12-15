# Exact wave readings and global decision limits

Nolan Downard and Dot research continuation, 2026-12-15 04:20 UTC.

- [SpikeWaveExact](SpikeWaveExact.lean) identifies the exact signed and absolute integrals of every nonempty finite block of dyadic shells with rational bills. [SpikeNormalizedMass](SpikeNormalizedMass.lean) identifies the actual absolute integral of shell n with the normalized rational 1/4^(n+1). [SpikeGeometricLedger](SpikeGeometricLedger.lean) gives the exact signed and absolute base-four arithmetic recurrences. The link from the full bills to those recurrences and the infinite-prefix total still need proof.
- [SpikeCofinalColor](SpikeCofinalColor.lean) identifies global cover-or-live, even for one particular fair relay, with the positive two-color infinite pigeonhole principle. [SpikeGlobalFloor](SpikeGlobalFloor.lean) derives decidable-stream LPO from it. These are implications and equivalences, not proofs of the principles themselves or of a strict separation.
- [PowerShortest](PowerShortest.lean) proves that every shortest checked XOR refutation selects a deletion-minimal circuit of at most n+1 rows. The converse fails for each n: a circuit of size n+1 can coexist with a shortest witness of size one.

[Independent Lean replay](EXACT-WAVE-READINGS-AND-GLOBAL-DECISION-FLOOR-REPLAY.txt).
