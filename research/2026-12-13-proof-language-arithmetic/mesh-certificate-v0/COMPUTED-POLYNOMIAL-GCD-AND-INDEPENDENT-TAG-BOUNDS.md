# Computed polynomial GCD and independent tag bounds (13:15 UTC)

Independent Lean 4.19.0 replay (6caaee842e94), exit 0; all 28 printed declarations are axiom-free, no sorryAx.

- **Executable zero-terminating pseudo-Euclid** (`MasonPseudoEuclid`). Coefficient rows suffice; fuel is derived from the divisor measure. The final row is explicitly an integer-polynomial combination of the inputs and is nonzero when either input is. A terminal row of exact degree zero yields a nonzero scalar Bézout certificate with actual cofactors.
- **Greatest common stock divisor** (`MasonEuclideanTransfer1315`, `MasonActualStockGcd1315`). An exact pseudo-remainder step preserves the common divisors in both directions after nonzero scalar clearing. The actual computed row stock-divides both inputs, and every common stock divisor stock-divides it. Thus the GCD notion here permits clearing denominators, as over the rationals, and is not a normalization or a claim about content in the integral polynomial ring. Derivative-common-divisor receipts are now computed for any supplied coefficient row. Literal fixtures give [2,0] for X and X−2 and [−2,2] for (X−1)^2 and its derivative. A unified scanner-to-Mason wrapper and the usual radical interpretation remain separate obligations.
- **Independent upper and lower allowance** (`IndependentTagBounds`). On every rational subinterval, the two directions can use different same-tag witnesses and different per-precision allowances. With an integrable reference and bare mesh supply for the target, these local certificates yield integrability and exactly the reference integral on all represented intervals. No allowance graph itself must be integrable or have an independent mesh supply.
- **Verified scanner counts** (`LedgerSweepMeter`). Keeps the exact old first-mismatch output. Counts visited cell pairs separately from positive-overlap ordinate comparisons. A passing run compares exactly the positive overlaps. A hit at zero-based (i,j) costs exactly i+j+1 active visits from the origin; the pulse fixture stops after one visit and one comparison. This is not a bit-complexity claim.

Replayed SHA-256 in source order:
- `862145e849c9ec9b0f386ddc24f8adee2546e1afe8e0b67113af7e1560a569ee`
- `b1ae8b37ffc379ae31fc22686e9c39727f82c3035718de4e768cc96396810e53`
- `78cc00c0500fa729b1fd88673e1b2ffb8b975334567a1e9d1b5c9b396746fea0`
- `f4439e2f9b3456b94f3a8a4a60a0bc995abd349b938ff6743447ed16012ce52e`
- `fddcfcc9f2de8748fcc9c87271e7d964371bce8e63fd0df276ee577490beae38`
