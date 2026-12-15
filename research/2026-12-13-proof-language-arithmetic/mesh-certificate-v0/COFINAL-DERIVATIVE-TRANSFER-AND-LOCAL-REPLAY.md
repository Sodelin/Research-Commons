# Cofinal derivative transfer and local replay

This checkpoint builds on [nonvacuous derivative tests and live contradiction proofs](NONVACUOUS-SLOPES-AND-INCREMENTAL-CONFLICTS.md).

- [SpikeDerivativeAgreement.lean](SpikeDerivativeAgreement.lean): two strict derivatives agree when arbitrarily nearby spans common to both tests give mutually matching slope cuts. The arguments may use different fields and ambient windows. A one-sided domination of the cofinal slope readings gives the same one-sided order of the derivative cuts. No equality of fields, tags, or integral readouts away from those spans is assumed.

- [SpikeAnchorUnique.lean](SpikeAnchorUnique.lean): cofinally many actual supplied secants on either allowed side suffice for uniqueness of an anchored slope, even without a global ordinary integral. When that integral is ready, the at-most-one criterion holds exactly in the closed domain. A point in the domain still need not have a derivative. The wave's anchored derivative at the accumulation endpoint exists and is uniquely zero.
- [PowerAudit.lean](PowerAudit.lean): independently check supplied next-cache layers on a chronological stream. The checker accepts precisely the canonical prefix through the first failure or exhaustion, returns the same state as the live generator, and explicitly leaves any unused suffix **unvalidated**. The result composes across batches and contains the shortest positional witness for the first failing prefix, not for arbitrary later input.

- [SpikeCropCoordinate.lean](SpikeCropCoordinate.lean) and [SpikeCropThreshold.lean](SpikeCropThreshold.lean): over all represented endpoints between one-half (excluded) and one (included), the endpoint is exactly one-half plus twice the absolute retained shell integral. The strict clipping criterion for the original seam ladder holds precisely above seven-tenths. At or below this threshold the two required peak conditions do not both hold. That does not decide optimal partitions there.

[Independent replay](COFINAL-DERIVATIVE-TRANSFER-AND-LOCAL-REPLAY-REPLAY.txt) records the compiler, exact source hashes, nineteen axiom-free checks, and executable audit outputs. This is not a full FTC or a claim removing the stated premises.
