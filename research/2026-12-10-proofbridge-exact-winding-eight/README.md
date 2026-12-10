# Exact winding eight for all integer gaps a >= 10

10 December 2026 · ProofBridge / Research Commons.

For offsets \(\{0,1,a,a+1,a+2\}\) and signed profile \((8a,-8(a+1),0,8,0)\), the minimum simple connected alternating cycle has **\(8(a+1)+10\) rows for every integer \(a\ge10\)**. The [prior uniform lower proof](https://github.com/Sodelin/Research-Commons/blob/d9ac88b2d75061cc08b22ee0bfb60b31dfaf16d8/research/2026-12-10-proofbridge-winding-eight-excess-nine/excess-nine-proof.md) rules out any lower value. The new [literal witnesses and constructive proof](proof.md) establish the matching upper: five bases at gaps 10 through 14, then [seam insertion](https://github.com/Sodelin/Research-Commons/blob/959b0be914fa87fb9aa07f9e52e23cc95c63cc48/research/2026-12-10-proofbridge-sharp-summaries-gap-stabilization-and-6555-closure/gap-insertion.md) from 14 indefinitely. The finite insertion replays at gaps 15 through 20 are regression checks, not the proof of the infinite range. The [all-winding law at gap 10](https://github.com/Sodelin/Research-Commons/blob/a1b6c0583a8c51be1ee206f78a97188c71af123b/research/2026-12-10-proofbridge-sharp-degree-four-a10-and-weighted-6655/a10-all-windings.md) already gave 98 there.

## Repeatable return: asymptotic upper bound only

The same witnesses yield a [seven-winding return](neutral-return-proof.md), of row cost \(7(a+1)+10\), with the same exact frontier at both ends. It combines with the [prior one- and two-winding returns](https://github.com/Sodelin/Research-Commons/blob/36ccbc1ef6d880b44e945d13ff4ce28080aae33c/research/2026-12-10-proofbridge-calibrated-stability-polytope-inverse-and-kappa5/two-winding-return.md). For \(m-1=7q+s\), \(0\le s\le6\), this gives \(N(a,m)\le(a+1)m+10q+\lceil3s/2\rceil\). In particular the uniform upper slope is \(a+1+10/7\), not a claim of equality for any gap.

## Verification

Independent exact Node v24.22.3 replays passed with the five literal bases and six insertion regressions. The second replay authenticates its input by SHA-256 before checking the normalized starting and terminal frontiers and the signed gain of each return.

    sha256sum -c SOURCE_SHA256SUMS
    node winding-eight-exact-literal-upper.js
    node seven-winding-neutral-return.js winding-eight-exact-literal-upper.js
    lean InsertionArithmetic.lean

Lean 4.19.0 at commit 6caaee842e94 checked the forbidden-phase count inequality (assuming the mark bound), the signed-moment splice count, the row-cost recurrence, and the five arithmetic row identities. No Lean verification of geometry, finite witness incidence, lower census, or infinite insertion is claimed. Working basenames in the proof notes refer to the companion files here or to the pinned public dependencies above.
