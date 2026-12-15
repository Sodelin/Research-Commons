# Cofinal endpoint tests, deleting null cells, and shifting formal roots

December 15, 2026, 11:30 UTC pass.

- [TwoEndpointAgreement.lean](TwoEndpointAgreement.lean): exact ordinary agreement on strictly interior rational spans already fixes all represented interval readouts for two integrable graphs. In combination with actual mesh supply and independent local boundedness at both endpoints, the theorem establishes integrability and all represented interval agreement without any endpoint test equality.
- [CofinalEndpointSpokes.lean](CofinalEndpointSpokes.lean): still fewer tests are enough if only the whole total and the two half totals are sought. Fix one strictly interior anchor and test left and right intervals reaching arbitrarily close to their respective ambient endpoints. This does not determine arbitrary interior interval readouts.
- [LedgerZeroCellDelete.lean](LedgerZeroCellDelete.lean): deleting a designated zero-width cell from a given finite real table preserves its exact score and literal readout. The other prescribed cells retain their tags and stock; the deleted cell was a separate point-support requirement even though its score was zero.
- [HornerRecentering1130.lean](HornerRecentering1130.lean): executable Horner recentering satisfies evaluation at offset (u) equals original evaluation at (r+u) modulo rational encoding, and preserves the coefficient slots. The existing exact multiplicity certificate can therefore be applied at any rational center. The proved derivative-survival statement is for the translated coefficient row; no general chain-rule comparison for original formal derivative rows or Mason–Stothers inequality is asserted.
- [CertifiedCoOwnerClean.lean](CertifiedCoOwnerClean.lean): two divisors with a supplied common unit line can be joined within one row exactly when their witnessed owner addresses coincide. In the disjoint case their product divides the whole roster, but has no owning row and no complete hit-or-inverse roster. This is a sharp restriction on composing ownership receipts, not a factorization assumption.

Lean 4.19.0 independently reproduced 29 named probes, all without axiom dependencies.
