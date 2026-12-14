# Closed slope bands survive fixed-edge refinement

Nolan Downard's derivation-language project. Continues the [all-secant reduction](ALL-SECANT-WINDOWS.md).

[Lean theorem](FixedEdgeLimit.lean): on one fixed edge, use rational interval reports with positive denominators. Reports must agree in the sense that each pair intersects, and widths must eventually fit every requested positive reciprocal precision. For a closed target band, overlap at arbitrarily late stages is equivalent to overlap at every stage. A strictly disjoint report would leave a positive rational gap that later narrow reports cannot bridge. A second sequence of reports that cross-intersects the first gives the same answer, so the criterion does not depend on the reporting sequence. This is an interval formulation of closed-band membership; it does not require a completed accumulation function.

Stock Lean 4.19.0 accepted the exact source. The two printed theorems use propext and Quot.sound only, no Choice or sorry. SHA-256 `f01fcc8acedbafccb6245a1c2c0c691c32a656807902ae40850fcd76ffdfde84`.

## Six-lane companion observations (hand arguments)
- One coarse overlap proves nothing; a single enclosure *contained* in the band is already sufficient. Exact boundary membership can persist without any finite positive-width report contained in the band.
- Preserve a requested physical window and precision as grids are refined. Shrinking the window at every grid can make all checks vacuous. The neighboring-triple and all-secant countable moduli are interconvertible by allowing one extra dyadic precision bit.
- A rational smooth-bump family gives rational answers to every rational point query, yet no finite collection of such queries identifies the derivative exactly in the black-box model.
- For ordinary anchored differentiability, first fix the nonzero probe and refine the anchor. One need not control every pair of probes that both approach the anchor. The latter is the stronger strict derivative question.
- A quantitative anchored remainder certifies straddling edges with an error proportional to their width. It does not by itself certify very short same-side edges. Strict precision slack gives a terminating rational-enclosure check, but generic exact equality at the requested boundary does not.
- The reciprocal lane is working on representative-invariant Cauchy names on top of the separately [checked reciprocal arithmetic](RECIPROCAL-WINDOW.md). This checkpoint does not claim a new quotient inverse.

No theorem here constructs the stable fixed-edge reports for every sampler or completes differentiation on arbitrary real inputs.
