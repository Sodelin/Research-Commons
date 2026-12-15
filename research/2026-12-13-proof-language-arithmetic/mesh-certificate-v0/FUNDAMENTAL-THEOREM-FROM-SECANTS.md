# Both directions of the FTC from compatible rational secants

December 15, 2026, 06:35 UTC. Seven modules and 27 axiom probes replayed in Lean 4.19.0.

[PacketFundamentalTheorem.both](PacketFundamentalTheorem.lean) proves exact endpoint recovery on every strict represented subinterval and strict interior differentiation of the accumulation. The input is a compatible rational secant packet on a strictly ordered rational window. There is no separate bound, value continuity assumption, integrability premise, sampler, or choice of real endpoints.

The packet itself must still supply rational values, compatible exact divided differences, and a joint modulus for the divided differences up to and including the diagonal. This is a general theorem for such packets, not a proof that every differentiable function supplies one. The proof uses a finite rational net only to derive a uniform secant bound; its endpoint identity is not a finite test or an estimate.

- [PacketFiniteBound](PacketFiniteBound.lean) constructs a bound from the packet's own modulus and a finite rational net, uniformly in both arguments.
- [PacketDiagonalControl](PacketDiagonalControl.lean) shows bounded diagonal readings suffice to deduce primitive continuity using the packet's modulus and exact increment identity.
- [PacketBothFTC](PacketBothFTC.lean) gives the forward theorem for any packet and carries the primitive modulus into the endpoint theorem.
- [SpikeCropRiskSelect](SpikeCropRiskSelect.lean) compares exactly the worst-case regrets at the two represented crop boundaries and characterizes the better fixed choice, with zero regret when the whole interval lies on the corresponding side of the threshold.
- [PowerTagBill](PowerTagBill.lean) proves that the canonical accepted stream uses exactly two to the augmented rank many tags at each consumed prefix. A dependent arrival does not grow that count, and no tags are consumed after first failure.

[Independent replay](fundamental-theorem-from-secants.log).
