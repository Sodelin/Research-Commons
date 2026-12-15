# Direct endpoint certificates and normalized meshes

The complete finite-search fallback is unchanged. The earlier `2x−1` fixture on `[0,1]` timed out after 8 seconds when forced through that fallback.

- `RawEndpointFirst.run` first checks exact endpoint values and both strict crossing orientations on the original coefficient expression, before factorization or mesh construction. Opposite signs yield a represented original root, and `refineCross` proves that every requested finite refinement stays within the original interval and preserves the oriented sign bracket. The two crossing tests (including a scaled negative slope) returned `[0,1]`, and an endpoint-root fixture returned exactly 1. One Lean compile-and-evaluation of this file took about 0.94 s wall on the test environment; this is not a uniform runtime bound.
- `NormalizedMidpointGrid.build` reduces each rational midpoint before recursing. Transport across rational aliases preserves the width guarantee and the outer endpoints. On the 16-cell fixture the largest sampled denominator fell from 128 to 16; the cell count did not change.
- `FastGuard.tryLocal` returns an actual accepted leaf at a supplied scale when one leaf suffices. A degree-zero row also admits a checked tree for a semantically equivalent literal constant, not a tree for the unreduced syntax.
- `GridPreflight` computed fallback scale 21,577,666,160,004 for `1+x²` and 521,970,179 for `x−1` on `[0,2]`, without allocating those grids. The separate typed controller returned a positive guard marker and a sign bracket in the respective fixtures without calling the fallback. Its positive marker proves a tree exists but does not return that tree as data.

Lean 4.19.0 replay exited 0 for all files below. Main root and guard claims report `propext` and/or `Quot.sound`; no reported new theorem uses `Classical.choice` or `sorryAx`. The general same-sign/even-root runtime remains unresolved. These are denominator results, not a claim of general numerical tractability or a full FTC.

- `RawEndpointFirst1950.lean` SHA-256 `61174582806c53b939e3aabd27466ae6a92674c84867767dcc0002e0865600c5`
- `NormalizedGrid1950.lean` SHA-256 `e03c65aaa19e7ea9ca706d019c9f498a6192e566be12b0f7fd9038f566f80988`
- `NormalizedMidpointGrid1950.lean` SHA-256 `7ae797359204f718fe04870e55f1d02b0f1f321ca8bba0970dab6611b86187f5`
- `FastGuard1950.lean` SHA-256 `a2f5f1d71cf39b5238d8159b4baa92801683c483df0dbf92df08af42083a2c8b`
- `GridPreflight1950.lean` SHA-256 `173b8671fd27af380ab4db8260874d27f0b05a574dd35b81696a4a8f3a33b712`
- `FastController1950.lean` SHA-256 `459319679f3d96e8edbc292ac9cdf1d6ad15a15abdac1d959cd7c1be08e9b6c5`
- `FastControllerFixture1950.lean` SHA-256 `19f52e647ba01a8a616b4fd135b0dc1397f745edc90cef7e0cc54260a3fddb06`
