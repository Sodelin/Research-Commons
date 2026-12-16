# Buffered local oscillation constructs integrals

`FiniteLayerCoverFTC0240.bufferedFTC` derives a supplied Cauchy integral and forward FTC throughout the represented closed interval, rather than requiring that integral. Its input is dense graph layers and, for each requested precision, a finite cover by buffered local charts. Individual charts can use different graph layers and input precisions. Taking a finite maximum and using layer clipping synchronizes the checks without a choice function.

`PointwiseBarFTC0240.integrate` starts instead from point-local layer oscillation at each represented point, dense supply of some Cauchy ordinates, and the **explicit** rational bisection bar principle. Each branch gives a completed cut, and its local bracket eventually contains a branch interval strictly. The bar produces a finite cover of rational cores. The constructive proof does not silently assume uniform continuity, a supplied integral, or all admitted names being Cauchy. An optional `integrateClassical` uses the existing classical discharge of the bar and **does** report `Classical.choice`.

`FiniteBufferedCover0240.mesh` computes one cutoff from chart collared bounds and local precisions; every sufficiently small cell then lies wholly in a chart. `TouchingCoverObstruction0240.arbitrarilySmallCrossing` proves that mere membership in a finite closed cover is not enough: arbitrarily small cells cross the seam of the two touching intervals.

`LocalLayerSupply0240` derives dense layers from density of supplied Cauchy ordinates or from cofinally dense layers. `LocalAccumulationRecode0240.forward` is a separate locality result: readiness on a smaller window suffices for the nearby ambient secants, including secants formed using any basepoint with supplied Cauchy prefixes. No ambient integrability is assumed there.

## Verification

Lean 4.19.0 commit `6caaee842e94`; each file below exit 0. Main buffered and explicit-bar theorems use `propext` and `Quot.sound`; the optional classical wrapper also uses `Classical.choice`. The named layer-supply statements are axiom-free. The finite synchronization and fine-to-integral interface use only `propext`.

- [FiniteBufferedCover0240.lean](FiniteBufferedCover0240.lean): `75cc57db2b0c540bf50ebb15ef57f77968b51811a9a8ab2fdbefac874769f781`
- [TouchingCoverObstruction0240.lean](TouchingCoverObstruction0240.lean): `11db21e7647fb3a2ea9ce18de91e48858705effd3fe556f4b45ae3704d8b6c52`
- [LocalLayerSupply0240.lean](LocalLayerSupply0240.lean): `98b68c60ebd46a852740cdaf6c11df63cec665f464d5a9eb1b55642875d40e19`
- [LocalAccumulationRecode0240.lean](LocalAccumulationRecode0240.lean): `d9f8122fd28711437f3e3dc0fdba0f656e69be9184b54858096539f68ac65692`
- [FiniteLayerCoverFTC0240.lean](FiniteLayerCoverFTC0240.lean): `ab1ea24ac7f9099a32c18c67753ff143f654a3b81e34c97898df66cb2ecbdbda`
- [PointwiseBarFTC0240.lean](PointwiseBarFTC0240.lean): `3854d0f55d981079dc3fc5966ed549e32378595a34175f84678469d4d8ac4f10`
