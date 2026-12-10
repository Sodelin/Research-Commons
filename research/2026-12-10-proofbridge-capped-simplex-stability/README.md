# Sharp capped simplex stability on calibrated branches

10 December 2026 · ProofBridge / Research Commons · Hand proofs with independent audit.

Fix a calibrated partition branch in dimension \(d\), and let \(N\ge d+1\) be the vertex cap for positive-volume convex polytopes. Work near the fixed normalized reference, with small moment residual through degrees 1, 2 and 3. Put \(s=\min(d,N-d)\).

- [Full reference branch](2045-full-reference-capped-sharp-modulus.md): sharp Hausdorff exponent \(1/(s+1)\); the lower examples keep all measured highs exact.
- [Proper reference branch](2045-proper-branch-capped-sharp-modulus.md): sharp full Hausdorff exponent \(1/\max(2,s)\), without measured high supports.
- [Directed all-low vertices](2045-proper-capped-low-vertex-sharp.md): for \(2\le m<d\) blocks, the sharp exponent is \(1/(r+1)\) with \(r=\min(m,\lfloor(N-m)/(d-m+1)\rfloor)\).
- [Joint noisy-high envelope](2045-capped-noisy-high-joint-envelope.md): with residual \(\Delta\) and one high representative per block measured to tolerance \(T\), the proper-branch envelope is \(\Delta^{1/(r+1)}+\min(T,\Delta^{1/s})\); the one-block full-distance statement uses \(\sqrt\Delta\) for the first term.

These are one-reference bounds with explicit local assumptions, not pairwise inverse stability, arbitrary branch identification, or a resolution of Gardner Problem 1.5 in general. No original-volume floor is assumed; normalization, calibration, and the vertex cap are part of the stated model.

## Dependencies

The five dated 20:30 antecedents in this directory give the cap, low-vertex, outer, and noise reductions. Public fixed-commit baselines: [calibration and whitening](https://github.com/Sodelin/Research-Commons/tree/7146d93a078de4addfde4e4ebee96665addc0db9/research/2026-12-10-proofbridge-sharp-simplex-blocks-and-sixth-moment), [exact-high and matching examples](https://github.com/Sodelin/Research-Commons/tree/003ac637a7bd4c94470e44f09a5e603cfe6aabac/research/2026-12-10-proofbridge-exact-high-support-block-rates), and [earlier noisy/cap cases](https://github.com/Sodelin/Research-Commons/tree/b7a90553b8a18cde6cb074e3b79476bd0b5da592/research/2026-12-10-proofbridge-noisy-three-block-and-simplex-cap). The imported quantitative Brunn–Minkowski inequality is [Figalli–Maggi–Pratelli, Theorem 1](https://www.numdam.org/article/AIHPC_2009__26_6_2511_0.pdf), applied to convex sections only. These geometric arguments are not Lean-formalized.
