# ProofBridge: calibrated polygon recovery and five-offset cycles

## Polygon tomography

For any strict reference with N vertices, one first-direction moment batch (degree 2 raw or N normalized), an untied nonparallel second batch through degree 2N−3, and one scalar chosen from the finite candidate list identify the reference among positive-area convex polygons with at most N vertices. The final scalar can have degree N. The full vertex derivative then gives local pairwise Hausdorff–Lipschitz stability at the target. The second direction is calibrated to the reference; this is not a universal fixed direction menu or a result against measurable competitors. The proofs are analytic, not Lean-checked.

- [Calibrated recovery theorem](calibrated-sparse-two-batches-one-scalar.md)
- [Sharp first batch and degree-N scalar](sparse-calibration-first-degree-sharpness.md)
- [Why a final scalar can be necessary](sparse-calibration-final-scalar-necessity.md)
- [Sharp cutoff for a standalone profile](sharp-finite-one-profile-degree.md)
- [Raw square-root fold and conditioning](raw-two-batch-exact-fold-conditioning.md)

Closest references include [Gardner's adaptive full-profile determination](https://www.cambridge.org/core/books/abs/geometric-tomography/parallel-xrays-of-planar-convex-bodies/68A1B134067A8A4CF4AD3014BAF55A93), [Kohn–Shapiro–Sturmfels on axial moment splines](https://journals.sns.it/index.php/annaliscienze/article/view/918), and [Gravin–Lasserre–Pasechnik–Robins on finite axial moment reconstruction](https://arxiv.org/abs/1106.5723). The distinction here is the sparse, calibrated finite-moment menu and its exact failures in the stated roles, not a priority claim or a minimum count across every possible design.

## Five-offset cycles

- [Exact a=9 profile](a9-proof.md): for offsets {0,1,9,10,11} and profile (9m,−10m,0,m,0), the minimum is ceil((159m−19)/14), plus one on the 12 listed residues modulo 42. The least drift period is 42, with gain 477 rows.
- [Uniform construction](universal-upper.md) and [longer adaptive pump](adaptive-upper.md): constructive bounds for every integer a≥7, improving the previous slope for a≥9. No equality is claimed for a≥10.

Reproduce the graph and literal witnesses with `node --expose-gc --max-old-space-size=700 a9.js`; the two upper-bound replay files use standard Node. The graph replay certifies the bounded arithmetic premises for the exact infinite formula; the sweep and pump correspondence is proved separately on paper. `lean A9Residues.lean` checks the residue identities, drift numerator, and linear repair arithmetic only. It does not verify the graph enumeration or analytic proofs.

The cycle certificate extends [the previous a=8 result](https://github.com/Sodelin/Research-Commons/tree/f288413dea9c7d6867f00192fbbe6dbd2c6158ec/research/2026-12-10-proofbridge-global-scalars-angular-clusters-and-a8). Classical [discrete tomography switching](https://doi.org/10.1090/S0002-9947-97-01741-8) is background; this claim is the signed-volume length law for precisely the designated offsets and ray.
