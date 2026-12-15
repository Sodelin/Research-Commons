# Range support, finite residue inventories, and additive ownership

December 15, 2026, 11:15 UTC pass.

- [AdditivePrimeOwnership1115.lean](AdditivePrimeOwnership1115.lean): on the existing integer host, witnessed divisibility is closed under sums and detects the missing term of an additive triple from the other two. One supplied Bézout certificate for the summands makes every nonunit divisor that appears have exactly one owner. The result applies even to composite divisors and does not assume a prime factorization function. The 1+8=9 example checks ownership of 2 and 3. This is a support lemma, not an abc height estimate.
- [LedgerInteriorSupport.lean](LedgerInteriorSupport.lean): if all tags are strictly inside the original span, genuine padding cannot expand that span. Thus actual populated boards can have equal readouts without a comparison receipt. A boundary-supported tag supplies a checked case where closed support does allow an extension.

- [DensePrefixTailRepair.lean](DensePrefixTailRepair.lean): dense prefix agreement plus ordinary supply yields a whole integrability law if fine meshes near the terminal endpoint have arbitrarily small signed oscillation. The individual tail readings need not be small, only their differences. A bounded endpoint neighborhood together with a certified shrinking extreme-rectangle bracket suffices. The proof does not silently assume whole integrability of the second graph or derive the explicit shrinking-width certificate from an assumed local bound alone.
- [CertifiedCRTStack.lean](CertifiedCRTStack.lean): a finite stack of Bézout certificates yields an explicit joint residue witness and exactly characterizes every other witness by the product congruence class. Pairwise certificates can build the prefix certificate when appending a new modulus. Equality of the imposed conditions entails agreement of the realized witnesses, even across different presentations; no general noncoprime test for arbitrary families is claimed.

Lean 4.19.0 reproduced 22 named probes, all without axiom dependencies. These are scoped results about the existing host and mesh checker.
