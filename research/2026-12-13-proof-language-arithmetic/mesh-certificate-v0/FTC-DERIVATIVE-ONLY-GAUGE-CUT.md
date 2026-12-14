# A derivative-only integral definition and finite gauge replay
2026-12-14 13:40 UTC · Nolan Downard research program

[IntrinsicGauge.lean](IntrinsicGauge.lean) defines strict lower and upper tests from the assigned slope data and its allowed tagged partitions. Neither definition mentions a primitive. For any valid covering gauge, arbitrarily fine rational-seam partitions with completed tags exist under binary bar compactness and a consistent assignment, without a primitive hypothesis. Independent gauges cross-compare by intersecting their neighborhoods. When a supplied primitive has the assigned pointwise derivative, the resulting strict tests equal those of its endpoint increment and form an inhabited cut. That correctness and cut-existence proof still uses the supplied primitive and bar. There is no identification with a standard library's Henstock–Kurzweil, Riemann, or Lebesgue integral.

[DerivativeLock.lean](DerivativeLock.lean) proves that all correct derivative witnesses agree at a completed point on a positive-width interval, including its endpoints. The proof obtains common nearby rational arguments positively separated from the center. One correct ordered pair per center suffices for increment comparison even if a raw assignment includes extraneous entries. [DerivativeEdge.lean](DerivativeEdge.lean) checks failure of uniqueness on a singleton, where no nearby distinct in-domain arguments exist. [CorrectGauge.lean](CorrectGauge.lean) selects the canonical relation of correct witnesses for a given primitive and removes a separate single-valuedness premise for that specialization. It does not make suitability of an arbitrary relation automatic.

[GaugeReplay.lean](GaugeReplay.lean) compiles a genuine weighted reading to a finite rational tree with cell bounds/readout and shared seams. The arithmetic checker does not need mesh scale, an original stage, tag chronology, a selector, or Cauchy data on the wire. It tests strict aggregate width and rational thresholds. Semantic soundness still needs local interval evidence and supplied seam values; the executable test alone does not verify an arbitrary analytic function or reconstruct the original tags. Four executable tests accept strict interior and reject threshold equality, zero precision, and an exact width boundary.

Independent Lean 4.19.0 replay (6caaee842e94), exit zero. All 29 displayed axiom probes clear. The theorem hypotheses remain in force.
- IntrinsicGauge.lean: `c7aa35e1fcfff576decc40c8150afcd1dd93346980dd4fa2cbf416af8eb8602a`
- GaugeReplay.lean: `62d7822c6a5ca2f732431d7053b9bef63ffc68f1c7031d8b19c81b0c01d98d4c`
- DerivativeLock.lean: `b0a9d0383a23411c1ae467a7f34231e562504885c9b8e6d7c69d3ef9d116ed45`
- DerivativeEdge.lean: `ae0b84e3f3d2ccb2bf1acba5ab724c314b2ed5df42b7d9ba00e23824c2c08468`
- CorrectGauge.lean: `b9156418d43042602e711fe3113d9dae27872a942f9c9438e23112a136522a0b`
