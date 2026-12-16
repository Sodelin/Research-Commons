# Multiplication and logarithm on completed points

`SignedRationalLogProduct0405.product` proves the full signed logarithm law for all positive rational inputs, including below and equal to one, from exact reciprocal scale transport and a chart seam. `SignedRationalLogQuotient0405.quotient` derives the rational quotient law.

`CompletedLogProduct0405.commonChart` extends the product law to arbitrary independently named positive points. The named product is constructed from freely chosen rational coordinates of the two factors. Rational probes of the three completed points converge to their genuine represented log readings, and the exact rational product law transfers through the cofinal comparison. No selected approximating sequence or synchronization between the factors is required.

`ExponentialProduct0405.law` now proves exp(T+S)=exp(T)exp(S) for arbitrary completed heights: construct the completed sum and product, check the product's represented logarithm equals the sum, and use uniqueness across independently witnessed positive charts. This is a derived law, not an added operation axiom.

**Factorial series.** `FactorialSeries0405` proves the genuine factorial partial sums form a Cauchy name with an explicit finite tail bound. `FallingWeight0405` checks the uniform finite deficit of the binomial weights, and `FinitePascal0405` matches the Pascal coefficients to falling factorials. The remaining step is comparison of the actual finite compound and factorial sums, hence their limit identification is not claimed yet.

Main dependencies: propext and Quot.sound only; neither Classical.choice nor sorryAx.

```
b5ac24a1598e7674da09bd0c240c1f4cb4c9c638571d52a948f14b482a4920de  SignedRationalLogProduct0405.lean
5dca2afd4263401618ba6d022873e1cfda16dad9225f8ded934335f07cfd8687  SignedRationalLogQuotient0405.lean
f3d91ae0af51a05a1b2aad568ae7d604064b7532acb3a1915e1375bf935ef605  ProductPoint0405.lean
6f4889ff40666492429050a27553b697f5e776bc0b0ba247edaf45fc29f537de  ProductChart0405.lean
d5e97452cf8a04218176f9d6fcdd30a0f0cb6784c1134145d39a597edc329082  RationalLogProbe0405.lean
7b889afb0dc2a18631d65c46eb641f1b8ac364384a40693ccb0c131546442239  CompletedLogProductTransfer0405.lean
9deabbc5d7ca1ef2a0f471014a381d287ca63f6f8512821ed1df4d75844217d4  CompletedLogProduct0405.lean
ef33e08654f354ce50a7566a52698ec1b3a8b1a490b7b0bfa90176fb690ce466  ExponentialProduct0405.lean
f53bbd1deaaf249bcff70e8dd123e45ce70414f6e7c3543ebddb6066d40d1587  FactorialSeries0405.lean
0dba04db5adef9177492937e17021f761dd484fed85c4fabc37392ee1c481205  FallingWeight0405.lean
02804fd09e4d0d172ab8de17a78d5b3772906f0da51604e68c5d3b896836497c  FinitePascal0405.lean
```
