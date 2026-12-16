# The actual completed exponential differentiates to itself

`ActualExpDerivative0415.derivative` verifies, at any completed real height T, that the signed difference quotient of the actual exponential approaches exp(T). Both height endpoints may vary independently and in either order. The resulting secant uses their original completed height names and the exponential output names; no logarithm-height proxy or supplied chart remains. Positivity and compact control for the required chart are derived by the construction.

`CompletedExpContinuity0415` obtains the local modulus from the exact lower rectangle for the logarithm increment. `ReciprocalSecantSwap0410` flips actual secants in both directions when the slope is positive. `SignedSecantRecode0415` replaces all four semantically equivalent representatives of a separated secant, with no dependency beyond propext. Reciprocal slope guards and exact cofinal double inversion complete the transfer of the already verified reciprocal logarithm derivative.

## Explicit enclosures of the same e

`EulerCompoundEnclosure0415.enclosure` proves for all n≥1 that 0 ≤ e−(1+1/n)^n ≤ 3/(n+1). It uses the reciprocal mesh rectangles and the exact one-sided comparison of log heights, independent of the factorial construction. `EulerFactorialEnclosure0415.arbitrary` supplies rational cut bounds to every requested precision directly from factorial partial sums and their strict tail. The checked decimal witness places e strictly between 2.718281828459 and 2.718281828460.

The derivative and enclosure certificates use propext and Quot.sound, not Classical.choice or sorryAx.

```
18d8dafab9e13ff7d4a548339c6f6190946a7ebcb9b790287fac73f9a65790f5  ReciprocalSecantSwap0410.lean
ae85af9734d9c5cdce89e122774e33dab3afce51b919f0036f96f553deb13efe  SignedSecantRecode0415.lean
fbee4b0d618230ff2062e09ccfaecab445d7963b259865405d209e80d13c7b7e  CompletedExpContinuity0415.lean
761eb2cb6f952ee9257c6c335d66abbb65c98493bf2c05c40b76ead7e9b0bd09  ReciprocalNameInvolution0415.lean
a6234c0c14925827d0fe043ccb4c93bd6a090cacfab0b04ce8f2b3394a1f1fa7  ActualExpDerivative0415.lean
0812b0da3b6688239e02c3bfaffafb0c31bea5662dfd1d9c343ffcda6427f9b8  EulerCompoundEnclosure0415.lean
7c551e11f0877ff95efdb6e2d64a00300c2ac7cb183c58e2132250f46427636c  EulerFactorialEnclosure0415.lean
```
