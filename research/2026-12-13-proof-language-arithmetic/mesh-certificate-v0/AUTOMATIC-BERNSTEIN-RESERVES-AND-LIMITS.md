# Automatic Bernstein reserve selection and its limits

Lean 4.19.0 independently replayed all five files below with exit 0.

- The eager compact signed runner now computes its upper cap from the controls and defaults to the positive integer reserve 1. A proof of that cap propagates to every subdivision path. The revised cap proof no longer uses Classical.choice. The caller need not supply a reciprocal budget or a cap; bounded depth is still chosen by the caller.
- Lower-only checking has exactly the same Boolean result as the two-sided checker with the automatic cap, in any degree and depth. Separately, success at any positive integer reserve implies success at reserve 1 at the same depth and controls; increasing depth preserves success. The lower-only implementation is not yet the eager runner's default.
- The hard quartic passes the default at depth 8, and the original quotient FTC is checked. This cheaper test can leave a much weaker reciprocal budget: the independent shifted fixture's unit-reserve budget is 491520 times the sharper reserve budget. The degree-eight sample also passes at depth 2 with both reserves.
- There is an all-depth boundary: [1,-5,7]/1 is positive but cannot pass this unit threshold at any depth, because one interior value is below the imposed margin. The exactly equivalent raw presentation [2,-10,14]/2 passes at depth 3. This is a failure of completeness and representation invariance of the selected reserve, not of the soundness theorem. No general rescaling search is included yet.

The named main declarations use propext and/or Quot.sound, not Classical.choice or sorryAx. No claim of universal early success, a sharp functional reciprocal bound or unrestricted FTC.

- `BernsteinEnvelopeNoChoice2110.lean` SHA-256 `9f9dfb646d06cdcd68629926662b07dec311cd93fa880f428f2eb0a96b16ed01`
- `AutoCompactFTC2110.lean` SHA-256 `23408dfe2180ed6b86d1d4b9ea678cf8f9aa65348039f468da8dd4ac852d1bac`
- `BernsteinLower2110.lean` SHA-256 `07917e69fe7b335fe0ff947bdd8eb4a2bce757302e532816ef41639352b25384`
- `BernsteinReserve2110.lean` SHA-256 `6ab545a2ff713541d2564022470aab04ae12a1bce523e3f3c026cf84f9f6b57b`
- `AutomaticCapAudit2110.lean` SHA-256 `e93cbc6cf2feb99cc4344433f366dc638e830498e43a7d9cec416d8056cf806b`
