# Exact winding-ten row minimum on the adjacent five-offset ray

For integers a≥10, among simple connected alternating bipartite cycles on offsets {0,1,a,a+1,a+2} with signed profile (10a,−10(a+1),0,10,0), the minimum number of rows is **10a+23**. Winding and gap refer only to this restricted family. The direct gap-10 test corroborates the existing published a=10 law (123 rows); the new range starts at a=11. The prior gap-eight and gap-nine theorems independently give 103 and 113, so the same formula also holds for the combined range a≥8. No general five-offset or other winding result follows.

## Proof and verification

- The [main proof](proofbridge-2026-12-10-2230-five-offset-winding-ten-exact-README.md) gives the upper construction and the C10 one-disk case. The [small-gap supplement](proofbridge-2026-12-10-2230-five-offset-winding-ten-gaps10-11-README.md) makes a=10 and 11 explicit.
- [C9 typed path](proofbridge-2026-12-10-2230-five-offset-winding-ten-C9-difference-README.md) and [C11/C12 and all-ordinary C10](proofbridge-2026-12-10-2215-five-offset-winding-ten-high-crossings-README.md) close the rest of the excess-twelve partition. The separately named alternate ordinary-disk proof is not needed; the complete exclusion is in the latter appendix.
- The static [replay table](replay-results.tsv) records native executions on the published sources. C9's nine preliminary caps are treated as possible, not as negative evidence. C11 can likewise allow two preliminary caps at its reference gap. No terminal result is capped. The interval/tree projection supplies necessary conditions; its negative result is sufficient for exclusion but its positive result would not prove realizability.
- [WindingTenArithmetic.lean](WindingTenArithmetic.lean) checks the count/parity partition, numeric transfer thresholds and final arithmetic inference under explicit assumptions. [DifferenceBounds.lean](DifferenceBounds.lean) checks parity conversion, integer interval branches and sound linear implications of bound insertion. Lean 4.19.0 checks these two isolated files, not the annular geometry, native search, shortest-path implementation, or overall theorem. Standard Lean axioms only; no project-specific axioms or admitted theorems.

## Pinned public dependencies

- [Quarter trace](https://github.com/Sodelin/Research-Commons/blob/3761a5c7c21d8380a127dc3e479cb0daa200708b/research/2026-12-10-proofbridge-sharp-large-gap-five-offset-slope/uniform-slope-one-quarter.md)
- [Crossing-preserving gap transfer](https://github.com/Sodelin/Research-Commons/blob/b1480aa38e1e6d46ef4e3956a4592f83794d44be/research/2026-12-10-proofbridge-eventual-winding-six-excess-eight/proofbridge-2026-12-10-2000-five-offset-gap24-ordinary-up-transfer-README.md)
- [Annular geometry and ordinary charts](https://github.com/Sodelin/Research-Commons/blob/c97a7e507dc6e1b7c985c23e60021cf1ddf2a657/research/2026-12-10-proofbridge-exact-winding-seven/winding-seven-proof.md)
- [One-sixth trace and crossing reductions](https://github.com/Sodelin/Research-Commons/blob/3761a5c7c21d8380a127dc3e479cb0daa200708b/research/2026-12-10-proofbridge-sharp-large-gap-five-offset-slope/support/2045-uniform-slope-one-sixth.md)
- [Winding-eight path/arm support rules](https://github.com/Sodelin/Research-Commons/blob/d9ac88b2d75061cc08b22ee0bfb60b31dfaf16d8/research/2026-12-10-proofbridge-winding-eight-excess-nine/excess-nine-proof.md)
- [Long neutral returns](https://github.com/Sodelin/Research-Commons/blob/3761a5c7c21d8380a127dc3e479cb0daa200708b/research/2026-12-10-proofbridge-sharp-large-gap-five-offset-slope/long-neutral-returns.md)
- [Seven-winding return](https://github.com/Sodelin/Research-Commons/blob/1c37ee98c1b2ccc8eb7c3dc63d6b4dbaf71e7253/research/2026-12-10-proofbridge-exact-winding-eight/neutral-return-proof.md)
- [Two-winding V₁Z and one-winding W returns (public rendering of cited proof)](https://github.com/Sodelin/Research-Commons/blob/36ccbc1ef6d880b44e945d13ff4ce28080aae33c/research/2026-12-10-proofbridge-calibrated-stability-polytope-inverse-and-kappa5/two-winding-return.md)
- [Gap eight, all windings](https://github.com/Sodelin/Research-Commons/blob/f288413dea9c7d6867f00192fbbe6dbd2c6158ec/research/2026-12-10-proofbridge-global-scalars-angular-clusters-and-a8/a8-all-winding.md)
- [Gap nine, all windings](https://github.com/Sodelin/Research-Commons/blob/ba56cb5559a845de6fa87b0ead0bdfa35b621c46/research/2026-12-10-proofbridge-calibrated-polygons-and-a9/a9-proof.md)

The two pinned JS inputs for the optional literal upper checker are [long-neutral-returns.js](https://github.com/Sodelin/Research-Commons/blob/3761a5c7c21d8380a127dc3e479cb0daa200708b/research/2026-12-10-proofbridge-sharp-large-gap-five-offset-slope/long-neutral-returns.js) and [winding-eight-exact-literal-upper.js](https://github.com/Sodelin/Research-Commons/blob/1c37ee98c1b2ccc8eb7c3dc63d6b4dbaf71e7253/research/2026-12-10-proofbridge-exact-winding-eight/winding-eight-exact-literal-upper.js). The checker confirms 61 literal cycles, not the unbounded hand construction.

ProofBridge / Research Commons, 2026-12-10.
