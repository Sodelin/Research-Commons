# Whole-basis invariance and polynomial scalars

**2026-12-15 15:00 UTC.** Independent Lean 4.19.0 replay exited 0. 24 named probes have no axiom dependencies; 5 report only `propext`. No `sorryAx`, `Quot.sound`, or choice appears in these probes.

- [Whole normalized basis invariance](MasonWholeBasisInvariant1500.lean): any two independently recoded raw coefficient rows related by nonzero scalar stocks yield literally identical ordered normalized multiplicity factor lists, or both reject as zero. This asserts row-list equality, not equality of numeric recombination ratios.
- [Quotient transport](MasonQuotientRestock1500.lean) constructs a nonzero scalar receipt when both dividend and divisor are independently represented. [Strip transport](MasonStripRowsTransport1500.lean) synchronizes the actual raw trace, [actual factor transport](MasonActualFactorTransport1500.lean) propagates that through the difference rows, and [normalization transport](MasonBasisRowsEqual1500.lean) gives literal output equality. The earlier [basis module](MasonRawMultiplicityBasis1440.lean) is unchanged except for an appended proof of its structural factor-row projection.
- [Polynomial integral scalar law](PolynomialIntegralScalar.lean): executable multiplication of arbitrary rational polynomial coefficients by any rational scalar, including zero and negative scalars, commutes with the primitive and represented strict-endpoint integral. The argument uses common rational endpoint brackets and does not assume separate endpoint primitive convergence. The scope remains represented polynomial integrals.

```text
f210df4b97f65018af7af8d88bd06193531a6291e6ff16682aed8d15681553e0  MasonRawMultiplicityBasis1440.lean
ea58b25064536a3c7d4d82ab42918346420978e6147df520b63484118efed847  MasonQuotientRestock1500.lean
d35b27627c68ab26167116301eefc8ed5eaf46d76180500d4e85cfe98e731372  MasonStripRowsTransport1500.lean
765fe8b1c1961c0377edc89a5cad8f9fc3585ed0936cbe3d6bb078629a638b86  MasonActualFactorTransport1500.lean
1001f265a2b08e7b80932c54eeac7a0df9fe354d1f864169c54106942fa9374e  MasonBasisRowsEqual1500.lean
25c078a352b5cb51c507a86be531a23a642080c0fd21ba058b87a427d921af6c  MasonWholeBasisInvariant1500.lean
b7a3febd3c9d6d93cc72020ef9a1fc6e95ee2980db26c1aff2a317af422d4440  PolynomialIntegralScalar.lean
```
