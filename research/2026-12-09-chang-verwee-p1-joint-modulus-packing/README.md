# P1 follow-through: pool the denominator count before applying Parseval

December 9, 2026. Late result from the six challenge-first lanes. This supersedes that packet's statement that interval localization had not been improved, in the precise positive-modulus-range setting below. Hand argument using the [Maynard–Pandey–Radziwiłł preprint v1, Theorem 1.1](https://arxiv.org/html/2608.14777v1#S1) and the previously stated short Bombieri–Vinogradov input. No new Lean check or pointwise estimate.

Fix the irreducible Pisot-unit companion system of degree L. In the notation of the [12:15 union result](https://github.com/Sodelin/Research-Commons/blob/7802cb654db327966da81107eb6d1ef4bd0995ba/research/2026-12-09-focused-1215-unions-bits-and-square-gaps/README.md), take K complete words at digit length m, V=β^(-m), U=KV, c=m log β/log X, k=log K/log X, Q=X^ρ, and X^(1−τ)≤Y≤X. A sufficient new averaged short-interval range, with fixed strict margins, is

    2L(c−k/2+τ)+(3L−1)ρ < 1,
    c−k/2+τ+ρ < 5/24.

The coefficient of ρ was 3L. The improvement is for the bound relative to U times the observed prime AP totals (power error), or U times expected prime AP totals with the short-BV log error. Choices of K words can vary across moduli and residues. This neither claims individual moduli at power scale nor improves the non-progression exponent from the same supplier.

## The changed argument

1. Use the existing anisotropic smoothing and Fourier ellipsoid, dimension d=L−1 and M=O(H^d/V) frequencies. For modulus s≤Q, twist j mod s, and Fourier mode h, choose a Dirichlet approximant with denominator q and quality B=max(q,qX|ε|) to the twisted phase. In a dyadic bin B≈R, write v=s q h. These v lie in the common expanded ellipsoid of radius O(QRH), with phase distance O(QR/X) from an integer.
2. The existing norm separation applies also across different s,j. It bounds the number of distinct v in the occupied bin by O(M(QR)^L/X): distinct phases are separated at scale V(QRH)^(-d), and applying the norm estimate to v itself absorbs the possible extra one in any occupied bin. For one v≠0, a nonzero integer lattice coordinate has X^o(1) possible factor pairs s,q dividing it. Given s,q, h is determined, and any twists for that triple have total normalized weight at most one (each carries 1/s). Thus the weighted bin size is at most X^o(1) M min(Q,(QR)^L/X), the other bound being the total number of s,h pairs.
3. Sum this bin bound with factor 1/R. The crossover is R_*=(QX)^(1/L)/Q; the result is O(X^o(1) M Q^(2−1/L) X^(-1/L)). The companion uniform truncated term costs M Q X^(-5/12) in the squared estimate. The sum of squared Fourier coefficients across s and normalized twists is O(QU) by Parseval; the residue-choice phase has modulus one. Cauchy–Schwarz therefore yields a total nonzero-mode abs-error majorant
   X^(1+o(1)) H^(d/2) sqrt(U/V) [ Q^(3/2−1/(2L)) X^(-1/(2L)) + Q X^(-5/24) ].
4. The previous smoothing-mass, prime-power, zero-mode and partial-summation estimates are unchanged. Use the two comparable endpoints for the short interval, and divide by the intended scale UY (weighted count). This gives the stated inequalities. At unequal stopping depths, split by depth and use the [challenge audit's square-summed envelope](https://github.com/Sodelin/Research-Commons/blob/2d923391db42343f9c3e347b2e85b59b0f08f3bc/research/2026-12-09-six-challenge-first-research-audits/README.md), with c−k/2 replaced by (c_M+log_X(1/U))/2.

Example: one word, L=3, c=.05, ρ=.07. The active constraint permits τ<.023333… instead of τ<.011666…, i.e. the weakest sufficient interval exponent improves from θ>.988333… to θ>.976666…. This is an improvement in the joint range, not a proof at the boundary.
