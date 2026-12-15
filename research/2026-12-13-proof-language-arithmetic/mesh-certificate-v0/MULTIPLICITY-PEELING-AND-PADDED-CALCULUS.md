# Multiplicity peeling and padded calculus

**2026-12-15 14:05 UTC.** Independent Lean 4.19.0 replay of four new modules exited 0; all 18 named axiom probes returned no dependencies.

- [MasonStripState1405](MasonStripState1405.lean): the actual emitted quotient rows alone compute the entire residual degree profile by scanning their degrees and taking suffix sums with terminal zero. No separate input degree list is needed.
- [MasonRosterPeel1405](MasonRosterPeel1405.lean): for any certified roster, drop the exponent-one entries and decrement the others. The resulting roster inherits its crossing Bézout receipts; its polynomial matches the actual derivative gcd up to explicit nonzero integer scales.
- [MasonStripScale1405](MasonStripScale1405.lean): coefficientwise proportional nonzero stock representations yield the same entire degree profile for actual stripping traces. A constructive proportionality witness propagates to the next actual gcd rows. This is not literal row equality.
- [PaddedAnchorChart](PaddedAnchorChart.lean): a rational zero pad to the left preserves the original represented strict-window readings and supplies a common strict anchor for every represented point in the original closed interval, including its left endpoint. The prefix differences compose without an orientation choice. Agreement with the original forward, coincident, or reversed reading still uses the supplied orientation evidence.

These results neither construct arbitrary factor rosters nor prove integer abc or an unrestricted real FTC.

```text
bea258cc1e9bab62be7dbcab40c1c2e2eecaf2d8ba73c6e40b0e45c03dad1294  MasonStripState1405.lean
c362d047e9aa0ca320ff77a56ebb3f9536e8c2606a03daf808afc5c14a99d0c1  MasonRosterPeel1405.lean
18eda04c3b7d773ae92ca0763258e73e83f7eaf6dc09a1f86833e6d1e6c159e2  MasonStripScale1405.lean
8ecbc276f5f17536bcd951aa591099fc2095859705d9897a48d2aa0db383f4b8  PaddedAnchorChart.lean
```
