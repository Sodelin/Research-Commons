# Constructing exponential at every rational height

`SignedRationalExp0350.exp` constructs an actual positive Dedekind point from any signed rational height h, with exact rational cut tests. `ExpEveryRational0350.every` verifies that the ordinary direction-free represented reciprocal integral from 1 to that point equals h, on a positive chart supplied by the construction. There is no assumed exponential, no supplied sequence, and no choice axiom.

For h>0, dyadic intervals give an explicit strict bracket, then locatedness and roundedness give the inverse cut. The integral round-trip is exact and the positive-height construction is a strict order embedding, independent of the chosen rational bracket or encoding. Its height-one specialization equals the previously constructed e. Height zero is the point 1. For h<0, reverse the rational log comparison by reciprocal, construct the reciprocal cut of the positive-height solution, and verify the represented integral from the left-side rational bracket tests. `ReciprocalCutPoint0350` exchanges the two cut tests and proves that applying reciprocal twice restores the original positive point; it only needs propext. The `ExpWidth0350` quantitative bridge relates strict rational interior separators of two inputs to separation of the actual log heights on a common positive chart.

**Scope.** Inputs to this exponential are rational heights. The corresponding result for arbitrary completed heights, and the full multiplication/derivative laws for the resulting exponential, are separate obligations.

**Prior checkpoint receipt clarification.** The published `LogBracketValue0345.lean` has SHA-256 06ee1ce227a0fb5d3f8bd42f7b9dc2a7473904b73a065aca15bfa59aab61ed1e (exact readback and separate successful Lean replay). Its import and uniqueness reference were redirected to the archived export; the previous note’s listed hash df480a… refers to the earlier equivalent worker source.

```
396a253d679b4ab706752beef29eb80e2401fa20323870f5605e5547311ad7aa  LogDyadicHeight0345.lean
1eeff126c73ea9b5a9e0600f318051b7253facc383e77b4747ca52e1b3f8edd0  LogInverseBracket0350.lean
a47d879c5aefe9ee75ee3cdfcd15c84b764fc79169cfb3dc81d497f1f04b198a  LogPositiveHeightBracket0350.lean
ad83c95b4ee1ea4f6a8d08dbd90bc650ae89bc9b1ac038e4850add77ac2fe456  LogChartIndependence0350.lean
eb1b3ecfce03df26e35c3f161188f7aac65c1500e1b65f62f6b2c598ab648651  ExpRepresented0350.lean
7df4285cabfa4a813e4a2017d1fadfce24783fd155f435f88cf47a525209fc4e  CertifiedExp0350.lean
8471fe03a7ca457679f3479b666c34768750cc618e3e21f3a52082fe4040b125  DeductiveExp0350.lean
17a64997f125846301c8197716405dfdf259137cb0a71399dfce0cece52d191a  ReciprocalCutPoint0350.lean
787ead4eda9d3d5d93c2d73223c06b394b3e3ca4e8ad7acd4a7ea42619d3c8a4  LogReciprocity0350.lean
50ea24fb392da7c100520721b9e0e6175366ae0e327fdc4b21c0cd896bc06c99  SignedRationalExp0350.lean
ffd879840d4f32c7a905486eccc066e6818b1c7c2b1e433fc7b09879ca8cd21f  LogLeftBracketValue0350.lean
da6261f116d38e98d0cf1ee2aed2926115b3523181f1b25b48f335df71212bd4  NegativeExpRepresented0350.lean
62f5a1f2852093980e1cd1cc9e1d4667bcf755dc3e0f6182925f96eefa0c9432  ExpEveryRational0350.lean
e3e79100896e174eaf6a2742cb565a24dfc0e3cb441ab58b9a8153ae8a073064  ExpWidth0350.lean
```
