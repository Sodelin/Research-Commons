# Completed endpoint transfer beyond rational functions

December 15, 2026, 06:30 UTC. Six Lean 4.19.0 modules replayed; 17 axiom probes clean.

- [CompletedPacket](CompletedPacket.lean) extends exact endpoint agreement to any compatible rational secant packet on a window. The only additional input is a common modulus for the primitive values. The result compares the actual integral readings on strictly ordered represented subintervals with the named difference of endpoint values.
- [PacketValueControl](PacketValueControl.lean) derives the value modulus from a bound on all secant readings and the exact secant identity. [CompletedBoundedPacket](CompletedBoundedPacket.lean) therefore needs no separately assumed value modulus. The packet still supplies a joint secant modulus; a derivation without these assumptions is not claimed.
- [SpikeLadderMidpointExec](SpikeLadderMidpointExec.lean) computes a midpoint decision from exactly the earlier two readings and positive combined error budget. Its worst-case loss is at most that budget, half the previous bound. The previously checked indistinguishable crop pair shows sharpness for deterministic Boolean rules on that transcript.
- [PowerTagStream](PowerTagStream.lean) verifies branch-only streamed cache receipts end to end, reconstructing masks internally and returning the original earliest failure and mask. Required bad layers are rejected and arbitrary unused layers are left untouched.

[Replay log](general-completed-endpoint-transfer.log).
