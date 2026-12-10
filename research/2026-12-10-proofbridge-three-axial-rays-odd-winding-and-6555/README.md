# ProofBridge: directional polygon recovery, odd cycle saturation, and weighted split-six 6555

## Fewer polygon measurements

- [Three equally spaced rays already suffice for N≥6](three-ray-global-N6-plus.md), using only normalized orders 1, 2 and 4. The same proof gives a scale-free radial minimum within the isotropic-covariance class and square-root stability toward the orbit. For N≥7 this is the least number of rays among menus measuring at most degree four, and only the equally spaced triples work, by the local obstructions in the next note. No analogous global three-ray cutoff for N=5 is claimed.

- [Equally spaced axial menus](degree-four-axial-menus.md): four equally spaced projective directions suffice globally for the regular orbit for N≥5. Four arbitrary rays need not suffice when N≥8. The exact local classification for N≥7 rules out global recovery for the other triples and every smaller menu. The examples separate global orientation from a nonsingular local derivative.
- [Flat uniform comparison](flat-uniform-radial-rigidity.md): zero centered cubic tensor forces containment of the covariance ellipsoid with squared scale three. In the stated covariance range, a clipped radial moment argument gives a quantitative inequality without assuming fourth-tensor isotropy. No unconstrained anisotropic conclusion.
- [Cubic pentagon calibration with two fifth phases](reflective-pentagon.md): global recovery holds against fewer-than-five-vertex shapes and affine-reflection-symmetric pentagons. Local pairwise Lipschitz holds among all nearby strict pentagons. Remote nonsymmetric aliases are not ruled out.

See the preceding [sharp complete degree-four and Fourier proofs](https://github.com/Sodelin/Research-Commons/blob/a1b6c0583a8c51be1ee206f78a97188c71af123b/research/2026-12-10-proofbridge-sharp-degree-four-a10-and-weighted-6655/README.md). Normal angles are modulo π. The exact symbolic Python check is limited to the stated moment/resultant identities, not a proof search over arbitrary pentagons.

## Odd winding lower bound

The [coprime paired-crossing five-offset ray](odd-saturation.md) misses the previous paired-crossing length by at least one extra row at odd winding m≥3: the new bound is (a+b)m+m. New scope is odd m≥5. The hand smoothing argument does not claim an exact value or asymptotic slope. Lean checks the cancellation-count arithmetic and the exact rational cap margin only.

## Weighted split-six profile

The [zero-tier weighted 6555 split-six branch](weighted-6555-index.md) is excluded on Gardner's fixed t=5 unordered menu for distinct centers and equal signed counts in every absolute mass tier. It does not require convex separation. This does **not** settle the sole-2:2 six or nonzero tier counts, or the broader measurable Gardner problem.

Replays: `node 6555-rank-two-inside-capacity.js`, `node 6555-rank-two-inside-label.js`, then `node 6555-rank-two-census.js > candidates.json` and `node 6555-rank-two-label-rank.js candidates.json`. Run `python verify-reflective-pentagon.py` with SymPy available, and `lean AxialAndOddArithmetic.lean`. The 6555 census is exact integer incidence and modular linear algebra, not a full Lean proof.
