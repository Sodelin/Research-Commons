# Verified rational-program FTC and its certificate boundary

## Rational expressions and arbitrary precision

The finite expression language admits rational constants, input, sum, product, and nested signed reciprocal. Every reciprocal carries a positive clearance label. A finite tree of rational seams is checked recursively: the denominator is separated from zero at each left sample with enough slack, and the leaf width is small compared with the inductively computed denominator modulus. This proves uniform clearance throughout the leaf. It also computes output bounds and moduli for the expression.

**RationalProgram.certified:** if the interval has positive width and verification succeeds, the ordinary integral cut and all represented subinterval cuts exist; marked-center ordinate and the forward window FTC follow. The ordinary tag graph can be an independently supplied dense partial subgraph. At each represented point and every positive precision request k, the quantitative bracket theorem supplies a rational window and a central sample. All ordered represented endpoints in that window, even on one side of the center, yield integral rates and preceding-basepoint secants within strict 1/k of the central evaluation. This is a forward FTC, not the general reverse FTC or all integration theories.

**RationalProgram.exact_criterion:** after allowing changes to the integer clearance labels only, acceptance of a finite certificate is equivalent to uniform guardedness. Evaluation stays unchanged, and a common fine-enough tree passes after making slack. Mere nonzero evaluations on rational sample points do not imply uniform guardedness. **RationalProgram.Unsafe.fails** checks that the reciprocal of x squared minus two on [1,2] has nonzero denominator at every rational input, but no Cauchy ordinary integral in this interface: its values on rational Pell approximants are unbounded.

## Chart orientation and machine labels

The sign of the oriented Cartesian determinant for a pair in any common signed hemisphere is positively witnessed by finite snapshots. Strict positivity is equivalent to the two chart parameters being strictly ordered with an explicit positive margin at at least one of the opposite endpoints. Antipodal endpoints are excluded; chart recoding preserves the assertion. No global ordering, winding, or common-hemisphere assertion is made.

The optimal divisor readers at any two certified sufficient depths are related by a uniquely determined direct relabeling. Decoding a representative and reclassifying it gives the reversible map without offset enumeration. It preserves start, every edge and full run, and acceptance. State IDs need not agree across depths; neither this nor the earlier exact depth theorem is a runtime-optimality claim.

## Replay

Twelve modules independently replayed in the listed order on Lean 4.19.0 commit `6caaee842e94` with `LEAN_PATH=.`. All exited zero. Of 70 axioms probes, 68 were clear. Only `RationalProgram.Unsafe.pointwise` and `RationalProgram.Unsafe.fails` use `propext` and `Quot.sound`; there is no `Classical.choice`, `sorryAx`, or added axiom declaration. [Lean receipt](RATIONAL-PROGRAM-FTC-LEAN-RECEIPT.txt).

| Module | SHA-256 |
| --- | --- |
| [RationalReciprocal.lean](RationalReciprocal.lean) | `96f6feedee34ca6797c973b57e7181247e9009b55d6ff4e71bf1021be1be6b83` |
| [RationalModulus.lean](RationalModulus.lean) | `ddc1f21dfe2bee13eba8ccdfbafd9b247a19bec340bbcba99b792c355618c9ad` |
| [RationalVerifier.lean](RationalVerifier.lean) | `ab363b76db13e356f213000cdcba08d99d7ceee68ce75c21003c3cf08300473f` |
| [RationalProgramFTC.lean](RationalProgramFTC.lean) | `0c8c23f4a1a2787539b0d1e3cda8bdfedb985740ef360431cc6084b50296b37a` |
| [RationalBrackets.lean](RationalBrackets.lean) | `2be2d7fcf0335f3afba3247a4e77cfaec7d49e20aaa108d131b1ba160d6110d5` |
| [RationalExamples.lean](RationalExamples.lean) | `b2fce3f116ba5b0f397cd6cb9231abd450c7cac32d64a04109b34249069b2f17` |
| [RationalCompleteness.lean](RationalCompleteness.lean) | `f88d2175a44da8b2cda51395083c4bc705582f8d8d03fc8cce159bbe1cf8898c` |
| [RationalPoleFailure.lean](RationalPoleFailure.lean) | `6bd596ea0e6833da87bf5ae1217ac9639b8b9970970da492d648ce2628682d32` |
| [ChartDeterminant.lean](ChartDeterminant.lean) | `374a96d846809b9c2255aef1c4d6cd5d78aec54e49eed21638d76b5a488b3ffd` |
| [ChartFactors.lean](ChartFactors.lean) | `eeb2f93f6f00f3673d1c45e342a0e7afb57ada335d0e00ee0c03ff2415ae9565` |
| [ChartOrder.lean](ChartOrder.lean) | `c7e36c5abf8e9c24f6bdd83dc906db5456a31348e4fa5a1411cbf4ca3344d81f` |
| [SuffixRelabel.lean](SuffixRelabel.lean) | `9e83e77c4fa81690cd9a71e9d0505c395a1cce0fb9eb15023fb82ff3cf9546b7` |
