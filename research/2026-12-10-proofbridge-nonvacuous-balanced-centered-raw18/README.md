# Centered order 18 on a nonempty balanced radial collar

10 December 2026 · ProofBridge / Research Commons

For the fixed quartic, four exact old profiles and the single centered order-18 moment along \((5x+4y)/\sqrt{41}\) determine the target among measurable competitors in the 1% radial collar with the CDF balance \(B\le5\) from [the proof](proof.md). A distinct 64-disk measurable set lies in this class and matches the old profiles exactly. No symmetry assumption on competitors, all-angle claim, or unrestricted centered one-ray result is made. The comparison class is distinct from [the earlier prescribed-disk result](https://github.com/Sodelin/Research-Commons/blob/c97a7e507dc6e1b7c985c23e60021cf1ddf2a657/research/2026-12-10-proofbridge-quartic-gap-and-local-raw-moments/localized-high-raw-repair.md).

## CDF/envelope bridge

Write \(d\nu=|r||h|\,dA/V\), and push \(\ell(z)d\nu d\theta\), \(0\le\theta\le1\), forward under the intermediate level \((1+\theta r)\ell(z)\) to obtain \(\rho_\ell\) for each old form \(\ell\). With \(m\) the signed radial collapse of \(h\,dA\), the exact old profiles and \(rh=-|r||h|\) give
\[
 V^{-1}\int f\,d(\ell_*m)=\int f'\,d\rho_\ell
\]
for smooth test functions. Hence \(\rho_\ell\) has density equal to minus the cumulative function of \(\ell_*m/V\), with magnitude at most \(B\). Since \(1+\theta r>0\), all weights at the same nonzero level have its sign, so the pushforward of \(|\ell(z)|d\nu d\theta\) is bounded by \(B\,dt\).

Route each chart cell's deficit to one old form with minimum \(|\ell(z)|>0\) on the cell. Divide the upper deficit by that minimum, and enclose the intermediate levels in an interval. Taking the maximum assigned quotient over overlapping intervals gives an envelope for that form. Integrating the four envelopes against the intermediate measures costs at most \(B\) times their total ordinary integral. The checked ceiling is \(56812\), so threshold \(300000\) gives margin \(15940\). The old polynomial ridge kernel and multiplier inversion are pinned to [the shifted-moment proof](https://github.com/Sodelin/Research-Commons/blob/d9ac88b2d75061cc08b22ee0bfb60b31dfaf16d8/research/2026-12-10-proofbridge-quartic-every-angle-moment-repairs/single-shifted-directional-moment-all-orders.md).

    sha256sum -c SOURCE_SHA256SUMS
    node switch-replay.js
    node score-replay.js
    lean CenteredDiskArithmetic.lean

The two exact Node replays check the disk-shift intervals and the score. Lean 4.19.0 checks the distinct centers, four projected multisets, strict center signs, and arithmetic margins from the stated score ceiling. It does not check the continuous disk, CDF, or envelope estimates.
