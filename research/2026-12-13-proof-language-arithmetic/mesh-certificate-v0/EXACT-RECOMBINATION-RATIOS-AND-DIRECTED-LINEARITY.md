# Exact recombination ratios and directed linearity

**2026-12-15 15:05 UTC.** Independent Lean 4.19.0 replay exited 0. 10 named probes have no axiom dependencies; 9 report only `propext`. No choice, quotient soundness, or admissions are reported.

- [Full exact alias invariance](MasonExactAliasReport1505.lean): duplicate coefficient spellings (including trailing zeros) produce exactly the same public normalized factor list and recombination stocks; zero rejection is included. [Reduced ratio uniqueness](MasonRatioCanonical1505.lean) uses cross-products, positive left stock, and coprime magnitudes. A genuine nonzero scalar recoding preserves the factor lists but [changes ratios by exact cross-multiplication](MasonCrossStockRatio1505.lean); in the mixed cubic example, multiplying the source by 2 or -3 gives final stocks (1,2) or (1,-3).
- [First active coefficient](MasonGaussLeading1505.lean): if earlier coefficients in each row are divisible by a given modulus, the product coefficient at the sum of the first active indices agrees with their product modulo that modulus. The result is general, but the zero-product clause is supplied; it does not yet prove the full primitive-product theorem.
- [Directed polynomial linearity](DirectedPolynomialLinearity.lean): addition, arbitrary signed rational scaling, and two-term linear combinations hold for all closed represented endpoints, including reversed or coincident endpoints, without selecting their order. This remains a represented polynomial integration theorem, not unrestricted calculus.

```text
d29959e66814a722706172c035699aa4d0976e638130b983458822c016a8d9ba  MasonCrossStockRatio1505.lean
345a1e0ff5bef385a71d80a471815156b0e78caaf78b056e160b7d9b82c6f20a  MasonRatioCanonical1505.lean
b2190fb1493fd1d3047d5223fad13d11efb91d5b75cd0075094737771405415f  MasonExactAliasReport1505.lean
5667d837565cd6f5852ac799c62bc752fb6ad4aa84020ab4478e7e4261d034c2  MasonGaussLeading1505.lean
d124c2c53240fd1f6101d5adbc69fbbbdc863752b3315c73fb95242faf9741ae  DirectedPolynomialLinearity.lean
```
