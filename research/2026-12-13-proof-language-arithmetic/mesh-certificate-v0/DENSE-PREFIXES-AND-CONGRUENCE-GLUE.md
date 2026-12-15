# Dense prefix tests and certified congruence glue

December 15, 2026, 11:10 UTC pass.

- [DensePrefixes.lean](DensePrefixes.lean): two ordinary integrable graphs need only agree on prefixes at a relative-dense set of rational test endpoints. Neither ambient endpoint has to be tested. An actual rational test point in the late endpoint bracket supplies a common local anchor without choosing a global sampler.
- [DensePrefixEndpointObstruction.lean](DensePrefixEndpointObstruction.lean): a graph admitting arbitrarily large tags at the right endpoint agrees with zero on every interior prefix and supplies full-window meshes, yet fails full-window integrability. Thus supply alone cannot replace the second integrability premise of the dense-prefix theorem.
- [LedgerEmptySeparation.lean](LedgerEmptySeparation.lean): equal zero readouts from empty boards at distinct original coordinates do not imply a native physical comparison receipt or a walk staying inside the empty-board class. The original span is exactly invariant in that class. This does not rule out unrestricted paths via populated boards.
- [CertifiedCRTWitness.lean](CertifiedCRTWitness.lean): a supplied Bézout certificate produces an explicit simultaneous residue witness and proves the entire solution class is a product-modulus class, without using remainder or choosing a canonical representative.
- [SharedModulusCertificate1110.lean](SharedModulusCertificate1110.lean): for moduli presented as (d u,d v) with (d\ne0) and a Bézout witness for (u,v), the residue targets glue exactly iff their difference is a multiple of (d). All solutions form one class modulo (d u v). Includes compatible and incompatible examples for moduli six and ten.

Lean 4.19.0: all 21 named probes reproduced; 16 are axiom-free, and the five shared-modulus probes report only `propext` and `Quot.sound`, not classical choice. These modules do not claim to derive the integer host, unrestricted CRT over arbitrary rings, a general calculus foundation, or number-theory conjectures.
