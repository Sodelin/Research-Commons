# Forward accumulation slopes, derivative-only seams, and reusable checks
2026-12-14 13:55 UTC · Nolan Downard research program

- [IntrinsicSlope.lean](IntrinsicSlope.lean) and [IntrinsicMetric.lean](IntrinsicMetric.lean) give the forward calculus direction for a base-point accumulation assembled from intrinsic integrals. At any represented center with the supplied local continuity test, actual signed secants along two independently moving, distinct rational endpoints converge to the assigned ordinate in either order. The local radius is uniform over those rational endpoints; the quotient reading cutoff may depend on their gap. Uses integrability and bar/assignment conditions on the relevant intervals for accumulation, and supplied center/ordinate data; it assumes no preexisting primitive. It does not yet give convergence with independently moving non-rational endpoints.
- [SeamSplit.lean](SeamSplit.lean) proves locatedness across a seam from inhabited located piece cuts, compatible assignment at the seam, and an explicit side decision at that exact threshold for all bounded tag cuts. It splits any crossing rational leaf at the seam. No bar premise for locatedness; bar on the pieces and compatible ordered assignments give exact additive identities. That one-threshold side decision is stronger than the usual two-threshold locatedness test; we have not shown it necessary or automatic.
- [GaugeRecode.lean](GaugeRecode.lean) and [GaugeCache.lean](GaugeCache.lean) verify reuse of a proof tree under independent rational encodings of every cell value, endpoint, seam, and query. The verdict and value are invariant without normalizing to a common denominator. An executable same-shape comparator lets cached evidence transfer without rerunning the aggregate sum; it does not verify authenticity or prove a runtime improvement. Three executable tests accept equivalent recodings and reject a corrupted value and a changed tree shape.

Independent Lean 4.19.0 replay (6caaee842e94) exit zero; all 29 displayed axiom probes clear. The theorem hypotheses remain explicit.
- GaugeRecode.lean: `38f32eb27e074d48a16bf3eb7442424c4157edbbdd29ceb5f2499877eadad066`
- GaugeCache.lean: `11f39598d20a284a6507002a96647aa9605a59bf2df5362b48fc3ad5f9bca244`
- IntrinsicSlope.lean: `900bcf74cb98cdfde89c89ba7ee01e7fc55d6df1bd96b90a80e92efd7437fde0`
- IntrinsicMetric.lean: `c328a080ab6929db7283083c206db022f97d4898eb6780c11aa793549d90a9cb`
- SeamSplit.lean: `4b1f1240945576b4b5737b7774dd38da89184ba483f911d9a825b56ada4a05bf`
