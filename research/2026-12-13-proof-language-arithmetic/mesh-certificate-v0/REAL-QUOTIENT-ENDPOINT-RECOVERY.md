# Reverse FTC for guarded rational functions at represented real endpoints

December 15, 2026, 06:25 UTC. Six modules, 24 Lean 4.19.0 probes with no extra axioms.

[QuotientRealEndpoint.checked](QuotientRealEndpoint.lean) proves that one accepted rational denominator certificate suffices for both calculus directions on the stated graph. For arbitrary rational polynomial numerator and denominator degrees and every strictly ordered represented subinterval of the certified rational window, the lower and upper cuts of the integral of the quotient-rule derivative agree exactly with those of the quotient's endpoint difference. The forward direction supplies the strict interior derivative of accumulation. This uses the repository's represented reals, not a claim about arbitrary Lean real types or arbitrary differentiable primitives. Poles are excluded by the certificate. The strict-span constructor only treats positively wide intervals.

- [PacketMeshExact](PacketMeshExact.lean) gives one precision threshold uniform across all rational subintervals and all allowed mixed meshes: errors scale with interval width, not leaf count. The exact endpoint increments telescope. This applies to any window packet, not only quotient programs.
- [QuotientMeshResult](QuotientMeshResult.lean) obtains agreement with the exact increment for rational tagged sums and supplies the quotient derivative graph's ordinary integration structure.
- [NamedWindowTransfer](NamedWindowTransfer.lean) transfers the uniform rational estimate to the completed endpoint names and identifies the resulting image as the difference of the individually completed quotient values.
- [PowerTagDelta](PowerTagDelta.lean) transmits a branch tag instead of a key and a full positional mask per canonical cache cell. The deterministic verifier reconstructs the original trace and rejects changed or missing tags. This is a proof of that encoding's cell count, not a universal storage or runtime bound.
- [SpikeLadderSharp](SpikeLadderSharp.lean) gives an exact twice-budget loss for the current selector, and two real crop fixtures with identical permitted readings but opposite winning choices. A fixed bit based only on that shared information must lose at least the full budget in one of the two fixtures; the exact endpoint is additional information.

[Independent replay](real-quotient-endpoint-recovery.log).
