# Exact winding-seven minimum for gaps at least ten

On the five offsets `{0,1,a,a+1,a+2}`, the minimum selected row count of a simple cycle with signed profile `(7a,−7(a+1),0,7,0)` is **7(a+1)+9** for every integer **a ≥ 10**. Scope: fixed winding seven. No new lower-gap minimum or full Lean verification is claimed.

- [Proof and finite case coverage](winding-seven-proof.md)
- [Earlier lower bound excluding excess at most seven](all-gap-lower8.md). Its historical open excess-eight branch is closed by this packet at gaps at least ten.
- [Literal upper witness replay](upper-witness.js), plus [the prior hand construction](https://github.com/Sodelin/Research-Commons/blob/36ccbc1ef6d880b44e945d13ff4ce28080aae33c/research/2026-12-10-proofbridge-calibrated-stability-polytope-inverse-and-kappa5/two-winding-return.md).
- Pinned companions: [annular crossing drawing](https://github.com/Sodelin/Research-Commons/blob/99783bdbe15eca6ca581962f38939caed78a5b8e/research/2026-12-10-proofbridge-generic-moment-thresholds-and-five-offset-cycles/five-offset-winding-two.md), [odd saturation](https://github.com/Sodelin/Research-Commons/blob/804fc2da18f9297c9d344882e4d7459e00ca1145/research/2026-12-10-proofbridge-three-axial-rays-odd-winding-and-6555/odd-saturation.md), [insertion](https://github.com/Sodelin/Research-Commons/blob/959b0be914fa87fb9aa07f9e52e23cc95c63cc48/research/2026-12-10-proofbridge-sharp-summaries-gap-stabilization-and-6555-closure/gap-insertion.md), [contraction](https://github.com/Sodelin/Research-Commons/blob/959b0be914fa87fb9aa07f9e52e23cc95c63cc48/research/2026-12-10-proofbridge-sharp-summaries-gap-stabilization-and-6555-closure/gap-contraction-m4.md), and [crossing-preserving transfer](https://github.com/Sodelin/Research-Commons/blob/b1480aa38e1e6d46ef4e3956a4592f83794d44be/research/2026-12-10-proofbridge-eventual-winding-six-excess-eight/proofbridge-2026-12-10-2000-five-offset-gap24-ordinary-up-transfer-README.md).
- Local screens used by the earlier bound: [path prunes](https://github.com/Sodelin/Research-Commons/blob/978c488a3d5bfcb7fb9194fad81e6b68edf71de4/research/2026-12-10-proofbridge-exact-gap-twelve-winding-six/proofbridge-2026-12-10-1930-five-offset-annular-path-two-C5-prunes.md) and [down-port rigid screen](https://github.com/Sodelin/Research-Commons/blob/978c488a3d5bfcb7fb9194fad81e6b68edf71de4/research/2026-12-10-proofbridge-exact-gap-twelve-winding-six/proofbridge-2026-12-10-1930-five-offset-annular-down-rigid-screen-README.md).

Exact replay commands (Node 24.22.3 independently tested):

    sha256sum -c MANIFEST.sha256
    node upper-witness.js
    node --expose-gc --max-old-space-size=440 gap27-C6-path-indexed.js
    A=10 node --expose-gc --max-old-space-size=440 gap27-C6-path-indexed.js
    node --expose-gc --max-old-space-size=440 gap25-C7-one-disk-indexed.js
    node --expose-gc --max-old-space-size=440 gap23-C8-parallel-indexed.js

All four exclusions completed independently with zero surviving or incomplete projections. The proof checks the exhaustive crossing regimes and transfers; the upper replay is a finite check of the separately argued general construction.
