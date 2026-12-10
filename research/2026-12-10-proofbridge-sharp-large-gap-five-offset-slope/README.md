# Sharp large-gap excess slope for adjacent five-offset cycles

10 December 2026 · ProofBridge / Research Commons · Independently audited hand mathematics with separate exact replays and scoped Lean arithmetic.

Keep the offsets \(\{0,1,a,a+1,a+2\}\) and signed profile \((am,-(a+1)m,0,m,0)\) on a simple connected alternating cycle. Let \(N(a,m)\) be the minimum number of selected rows.

- [Uniform lower bound](uniform-slope-one-quarter.md): for all integer \(a,m\ge2\), \(N(a,m)\ge(a+2)m-1+\lceil(m-1)/4\rceil\).
- [Explicit upper family](long-neutral-returns.md): for \(n\ge1\) and \(a\ge5n+7\), a return from the frontier to itself adds \(4n+4\) winding units, at cost \((4n+4)(a+1)+5n+6\). This gives an explicit upper bound, including the residual windings, with no need for a search.
- Combining these, both the large-\(a\) limit of the inner liminf and the large-\(a\) limit of the inner limsup of \(N(a,m)/m-(a+2)\), with **\(m\to\infty\) first**, equal \(1/4\). No fixed-gap exact slope, fixed-gap existence of a slope, or finite exact minimum is asserted here.

## Proof dependencies

The historical source basenames and hashes in the hand notes refer to the frozen proof support or the corresponding public baselines. The earlier fractional bounds below are supporting derivations, not separate headline results. The path-combinatorics audit uses the exact sketch/slot claims from those notes, not their titles as assumptions.

- [2045-uniform-slope-one-sixth.md](support/2045-uniform-slope-one-sixth.md)
- [2100-uniform-slope-three-sixteenths.md](support/2100-uniform-slope-three-sixteenths.md)
- [2100-uniform-slope-one-fifth.md](support/2100-uniform-slope-one-fifth.md)
- [2100-uniform-slope-three-fourteenths.md](support/2100-uniform-slope-three-fourteenths.md)
- [2100-uniform-slope-two-ninths.md](support/2100-uniform-slope-two-ninths.md)

Immutable public baselines:

- [Paired-crossing geometry](https://github.com/Sodelin/Research-Commons/blob/3a232cf4c52e8d824a2ffc9f2b2a800249210d9d/research/2026-12-10-proofbridge-generic-moment-thresholds-and-five-offset-cycles/five-offset-winding-two.md)
- [Annular path and paired-slot prunes](https://github.com/Sodelin/Research-Commons/blob/978c488a3d5bfcb7fb9194fad81e6b68edf71de4/research/2026-12-10-proofbridge-exact-gap-twelve-winding-six/proofbridge-2026-12-10-1930-five-offset-annular-path-two-C5-prunes.md)
- [Down-rigid screen](https://github.com/Sodelin/Research-Commons/blob/978c488a3d5bfcb7fb9194fad81e6b68edf71de4/research/2026-12-10-proofbridge-exact-gap-twelve-winding-six/proofbridge-2026-12-10-1930-five-offset-annular-down-rigid-screen-README.md)
- [Gap-13 exact packet](https://github.com/Sodelin/Research-Commons/blob/003ac637a7bd4c94470e44f09a5e603cfe6aabac/research/2026-12-10-proofbridge-exact-gap-thirteen-winding-six/proofbridge-2026-12-10-2000-five-offset-gap13-exact-README.md)
- [Even saturation](https://github.com/Sodelin/Research-Commons/blob/1bc0685494b4ad2e9db8f6f23436a3cbbe60127d/research/2026-12-10-proofbridge-unrestricted-radial-even-windings-and-6555/even-saturation.md)
- [Ordinary one- and two-winding returns](https://github.com/Sodelin/Research-Commons/blob/36ccbc1ef6d880b44e945d13ff4ce28080aae33c/research/2026-12-10-proofbridge-calibrated-stability-polytope-inverse-and-kappa5/two-winding-return.md)

## Replay and verification scope

    sha256sum -c SOURCE_SHA256SUMS
    node long-neutral-returns.js
    lean QuarterArithmetic.lean

The stock Node v24.22.3 replay checked 160 literal prototypes, 13,920 total prototype winding units and 96 repeated compositions; separate hand proof supplies the infinite family. The hand proof and dependency chain for the lower bound were independently reviewed. Lean 4.19.0 at commit 6caaee842e94 verified only the substitution and rounding of the charge inequality, the numerator identity for the upper-block ratio, and a consequence of the trace in an equality regime. It does not prove the slot reservations, crossings, interval disjointness, or the limiting argument.
