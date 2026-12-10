# ProofBridge: sharp regular polygon measurements and the exact a10 cycle law

## Regular polygon measurements

- [Sharp global degree cutoff](sharp-normalized-degree-four.md): for N≥5, complete normalized moments through degree four identify the rotation orbit among positive-area convex polygons with at most N vertices without measuring area. A scaled square matches degree three. For N=3 and N=4 the minimum is two and three, respectively.
- [Exact raw and normalized tangent rank at regular references](regular-all-degree-tangent-rank.md): rank min(2N−1,4d−3) for 2≤d<N and full rank starting at degree N, with separate small-degree cases. Degree floor(N/2)+1 is the first to leave only infinitesimal rotation. This is a derivative statement at a regular reference, not a generic shape claim.
- [Degree-four rank, stability and added scalar count](degree-four-rank-and-stability.md): two independent degree-N phases recover orientation globally on the regular orbit. They give pairwise local Lipschitz only at N=5–7, and sharp **pointwise** square-root recovery at N≥8. The sharp calibrated count for both kinds of recovery is max(2,2N−13) with generic shifted degree-N scalars. No claim that degree three plus two extra measurements fails at N=5.

These are analytic results; `RegularRankCounts.lean` verifies the integer rank-transition consequences, not the Fourier or moment proofs. The [previous packet](https://github.com/Sodelin/Research-Commons/blob/ff656b1ed54b1550bffffc7e607d5cee809c7f3a/research/2026-12-10-proofbridge-normalized-regular-fiber-and-mixed-pumps/README.md) contains the annular-support proof, a second regular recovery route through degree N−1.

## Exact a10 cycle law

On offsets {0,1,10,11,12} and signed ray (10m,−11m,0,m,0) the [exact minimum row count](a10-all-windings.md) equals ceil((593m−65)/48), plus one precisely for residues 6, 9, 12, 14, 15, 20, 26, 29, 32, 40, and 46 modulo 48. The least eventual drift step is 48, with 593 extra rows and no transient.

- `node --expose-gc --max-old-space-size=450 a10-verify.js` independently passed the full replay, including all 48 minima and 144 literal cycles. The original and independent native runs took roughly four to five minutes; allow approximately 0.8 GB RSS.
- `A=10 node --max-old-space-size=450 a10-forward-scan.js` checks the anchor lower potential on all 91,386,669 forward arcs. `A=7 node a10-inverse-calibration.js` cross-checks the inverse generator on a smaller menu. These are exact finite calculations with the analytic sweep/pump argument, not a full Lean proof.
- `lean A10Residues.lean` checks the residue table arithmetic, gcd, drift and linear repair equations only.

## Gardner weighted proxy

[Complete weighted 6,6,5,5 profile exclusion](weighted-6655-index.md) for the fixed Gardner parameter-5 menu, 7 centers of each sign with strictly positive absolute weights, and one-sided convex separation. The zero/nonzero mass-tier branches have separate hand arguments and exact finite replays. No general measurable-set or full Gardner 2.8 conclusion follows.
