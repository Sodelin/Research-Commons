# Self-certified primitive rows and polynomial linearity

**2026-12-15 14:50 UTC.** Independent Lean 4.19.0 replay exited 0. 11 named probes have no axiom dependencies; 15 report only `propext`. No `sorryAx`, `Quot.sound`, or choice appears in these probes.

- [Automatic primitive certificate](MasonAutomaticPrimitive1450.lean): [extended Euclidean terms](MasonPolynomialContentTerms1450.lean) synthesize a finite indexed integer combination equal to content for every coefficient row. All actual returned normalized basis rows [carry compactness](MasonBasisProperties1450.lean), and the generated unit witnesses pass the separate normal checker. [Normalized row uniqueness](MasonCanonicalUnique1450.lean) also proves independently normalized live proportional rows literally agree, by the gcd content rather than the generated witness.
- [Reduced stock conditions](MasonStockReducedProperties1450.lean): the actual normalized basis output has positive left stock and coprime stock magnitudes. This is a property of the final certificate, not a performance claim about the internal algorithm.
- [Polynomial integral linearity](PolynomialIntegralLinearity.lean): coefficient-list addition, including unequal lengths, and independent constants commute with the exact polynomial primitive builder up to the stated evaluation equality. The represented strict-endpoint integral of the sum is exactly the sum of the independently valid represented integrals. Scalar/affine substitutions and arbitrary real integrands are not included in this theorem.

```text
ef9d401c26c990e1e0a3793ba70f8132fcfe94582e631a436ca0d6be33a001fa  MasonBasisProperties1450.lean
97cfaa3671139d1e9ff11ef0a9913cf5a08532ccbeb7b0b48e6c1ae418ee74cd  MasonStockReducedProperties1450.lean
7889a0f91b2dd53379d0ff29fe1be99cc9dcc3b692084ade02521788c7a53788  MasonPolynomialContentTerms1450.lean
1afec6fe3716008dab40ce63826000a67ac1094d6a65aa28c025e644b1de092a  MasonAutomaticPrimitive1450.lean
a83b8438e0b63bf817961acfd19c61647e9f495c3eba8d97e440d2433c7f1d41  MasonCanonicalUnique1450.lean
a50e6fa921f5a4ab62114b324c50787150461b20124cbc40ba3df2a1d5f26b03  PolynomialIntegralLinearity.lean
```
