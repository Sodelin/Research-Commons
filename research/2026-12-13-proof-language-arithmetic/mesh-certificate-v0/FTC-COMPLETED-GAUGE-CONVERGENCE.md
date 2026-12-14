# Reverse calculus by completed-tag gauge accumulation
2026-12-14 13:30 UTC · Nolan Downard research program

## Verified convergence
[GaugeLedger.lean](GaugeLedger.lean) telescopes the lower and upper cell enclosures across arbitrary certified binary divisions. Each ledger brackets the primitive endpoint change; the full width is at most interval width divided by the chosen accuracy parameter. No common integer stock, rationalization of completed tags, or prescribed refinement is needed.
[GaugeReadings.lean](GaugeReadings.lean) admits every rational value inside every certified ledger narrow enough for that level. These readings exist, are Cauchy, and have both strict rational cuts of the primitive endpoint change. The theorem keeps rational endpoint and primitive supply, pointwise signed derivative and binary bar compactness. It does not require the derivative to be continuous.

This is not yet an intrinsic integral defined solely from the assigned derivative: the admission certificate checks the supplied primitive via its local charts. It is also not ordinary convergence over all small global meshes. A derivative-only gauge interface and its independence from the particular primitive are the next comparison.

## Verified obstruction for ordinary meshes
[MeshSpike.lean](MeshSpike.lean) proves that, given valid ordinate families with exact value zero at zero and exact value D at the point 1/D for every D at least two, retagging the first short cell while leaving its suffix identical gives two legal whole-interval readings separated by at least one at every ordinary precision level. [MeshChart.lean](MeshChart.lean) proves that no uniform mesh threshold can admit all those designated right-endpoint tags under the stated primitive marks and chart compatibility. This does not rule out adaptive meshes or alternate tags.
A hand model is x² h(frac(1/x²)) for nonzero x and zero at zero, with h(t)=t(1−t)(2t−1)/2. The endpoints of h have the same value and first derivative, so the periodic patch is differentiable; boundedness of h gives derivative zero at zero. The derivative at 1/D is D. The native result verifies the consequence of the exact marks, not this differentiable model or its completed derivative representation.

## Verified quotient gate
[RateGate.lean](RateGate.lean) accepts a finite signed determinant gap with measured error bounds and converts it to apartness. It supplies a Cauchy quotient preserving strict tests under independent recodings of all inputs. With matched valid bounds, a failed tighter test certifies closeness, not equality. Existence of a good cutoff is not a claim that a uniform computable modulus has been extracted.

Independent Lean 4.19.0 replay (6caaee842e94), exit zero, all 33 displayed probes have no axiom dependencies. Mathematical hypotheses remain explicit.

Source SHA-256:
- RateGate.lean: `801a0a47688b31c140c3fbb9a5cd6c892e806af3e6dcfe5692f95323702421e8`
- MeshSpike.lean: `f1adaee8694e83bab301ce76335f8d1c90150e5d776277356e280ff92b087295`
- MeshChart.lean: `d85ce4c24cd62203a81f6ee4420d590abd00510f7b72404a590345da36b3c7f9`
- GaugeLedger.lean: `17711c10f989d99b7c7d1abc726f79758bbab4e88bc586e03598a31711f396a5`
- GaugeReadings.lean: `ddd7542b8aed63d1247483e189f99832844230862fc821a66d9ee8aba75ed302`
