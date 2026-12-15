# Terminal boundedness and exact constructive certificate transport

December 15, 2026, 11:20 UTC pass.

- [LocalBoundTailRepair.lean](LocalBoundTailRepair.lean): with ambient mesh supply and dense tested-prefix agreement against an integrable graph, whole-window integrability is equivalent to a rational ordinate bound in some neighborhood of the terminal endpoint. The theorem constructs a sufficiently narrow rational strip from that single neighborhood box. This removes the need to supply a width witness. The bound is on all admitted ordinates nearby, not just the fiber exactly at the endpoint.
- [LedgerPaddingSupport.lean](LedgerPaddingSupport.lean): a positive rational span admits a native table over the saturated graph exactly when the original graph has an admitted tag and readout somewhere in the closed span. A single boundary tag can support any outward extension by actual splicing after exact rational recoding. This is for one pad, not an arbitrarily fine mesh assertion.
- [BezoutTripleTransport1120.lean](BezoutTripleTransport1120.lean): if `a+b=c`, a witnessed Bézout identity on any one pair yields identities on both others by explicit integer coefficient changes. Neither a gcd computation nor independent coprimality assumptions enter this transfer. The forward/backward coefficient round trip is literal, and any pair can drive the existing nonunit ownership theorem.
- [SharedModulusDegenerate1120.lean](SharedModulusDegenerate1120.lean): removes the nonzero common modulus assumption in the supplied-witness gluing theorem. Modulus zero represents literal equality, so either the two targets are identical or there is no joint solution.
- [CertifiedTripleOwnership.lean](CertifiedTripleOwnership.lean): given one product-divisibility witness and proof-carrying hit-or-inverse reads for the first two summands, construct the unique owner of a nonunit divisor, including its explicit quotient and exclusion proofs. The read availability is not claimed for arbitrary moduli, and no height estimate follows.

Lean 4.19.0 independently reproduced 26 named probes. Twenty-five are axiom-free; general shared-modulus gluing has only `propext` and `Quot.sound`.
