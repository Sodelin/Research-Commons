# Normalized multiplicity and polynomial primitives

**2026-12-15 14:45 UTC.** Independent Lean 4.19.0 replay exited 0. 21 named probes have no axiom dependencies; 14 report only `propext`. No `sorryAx`, `Quot.sound`, or choice appears in these probes.

- [Normalized executable basis](MasonNormalizedBasis1445.lean) removes coefficient content, normalizes the leading sign, trims trailing zeros, and cancels the common stock of its final exact coefficient equality. The mixed cubic `[1,-1,-1,1]` now returns `[[1,1],[-1,1]]` and stocks `(1,1)`, without supplying a roster. The generic [restocking transfer](MasonBasisRestock1445.lean) preserves squarefreeness, all pairwise Bézout receipts, and indexed power recombination. [Integer gcd content](MasonPolynomialContent1445.lean), [trim and sign](MasonLeadTrim1445.lean), and [ratio reduction](MasonStockRatioReduce1445.lean) make the independent bookkeeping obligations explicit. Final normalization uses standard integer arithmetic; no claim that unnormalized internal pseudo-Euclidean stocks cease to grow.
- [Normal-form uniqueness](MasonPrimitiveUnique1445.lean) and its [checker](MasonPrimitiveCheck1445.lean) certify literal equality for independently provided positive-leading tight rows with coefficient-combination witnesses of content one under nonzero scalar proportionality. This witness checker does not yet synthesize the weighted combination used in its representation.
- [Polynomial primitive builder](PolynomialPrimitiveBuilder.lean): computes the primitive of any rational coefficient list, including empty input, by inserting an arbitrary integration constant and dividing each coefficient by its new positive exponent. It derives the local width remainder and exact represented integral for the original polynomial graph. Changing the arbitrary constant leaves all represented increments unchanged. No claim for arbitrary non-polynomial functions.

```text
71b70c1caecdeba4f5f8ffc0ac93f311de50b3cf679f20d35a40e261bdb56d78  MasonBasisRestock1445.lean
97a12c503663d39e83661a23ca217d535b76470f42245feb2df8c8c7c9d5fb98  MasonPolynomialContent1445.lean
acf43cfaa23e27fbfc898a262e5dead11ebed4acc27e6b2068c9cb81256821b2  MasonLeadTrim1445.lean
ae324007c4c1dc1a62e384df6a04790423cc0e3822df6f0d2e802ac64cd6ed2a  MasonStockRatioReduce1445.lean
52d8b7e50918c106e7aeb306d55e74f35d758cdcce8aaa9208381a05bbbf859e  MasonPrimitiveUnique1445.lean
2f30c8467fda89bd2031318958de76d50095888529a579d881db089aeca5bc02  MasonPrimitiveCheck1445.lean
b737ba4fd71861beb1dfc63702805fed8bc0ac78e8a4bbebd5d31904438c099a  MasonNormalizedBasis1445.lean
0bc7fa15015f412a0f8b45c967ca75fe37d9e1e04de709df301f4b1befc806ff  PolynomialPrimitiveBuilder.lean
```
