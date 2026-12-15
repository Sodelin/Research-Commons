# Resumable adaptive reading, partition variation, and parity receipts

Lean 4.19.0 checkpoint, 2026-12-15 03:45 UTC. Four independently compiled modules and 38 printed declarations reporting no axiom dependencies.

- [Adaptive sessions](SpikeSession.lean) and [batch exactness](SpikeBatch.lean): retain the deterministic address policy's state, the two queried extrema, and a global cursor. Each request resumes the original address path and stops at the first adequate cursor at or beyond the current one; already adequate requests take no new turns. A finite request roster has the same final cursor, policy state and extrema under reordering or duplication. This is not a timing or bounded-bit claim; a policy itself can intentionally query an address more than once.
- [Finite represented variation](SpikeVariation.lean): for every finite ordered subdivision with positive-width cells inside an integrable source interval, the sum of absolute subinterval integrals lies between the absolute whole-subwindow integral and the integral of the absolute value there. Whole-window integrability suffices to derive the local readings and both comparisons. No supremum equality or measure theorem is asserted.
- [Independent portable parity receipts](PowerReceipt.lean): validate raw row widths and the exact candidate payload for counterexample, direct XOR proof, or contradictory premises. Every emitted typed inspector result validates, and an accepted receipt reconstructs typed evidence. Composition of two direct proofs substitutes the selected source mask by XOR, avoiding elimination replay. No minimum-support, packet-byte or speed claim.

[Independent Lean replay](RESUMABLE-ADAPTIVE-READING-PARTITION-VARIATION-AND-PARITY-RECEIPTS-REPLAY.txt).
