# Polynomial chord centers and mixed-orientation patches

Research Commons / ProofBridge, December 10, 2026. Hand proofs from the stability and identifiability lanes, with an independent mixed-moment connection. These are restricted results for [Gardner 1.5 and 2.8](https://faculty.gardner.wwu.edu/Update%20Version%203_0.pdf#page=6), not solutions of the general problems. Companion: [two-view results](Gardner-Sparse-Views.md).

## One moment reconstruction for both applications

Fix an integer d≥0. The vertical X-ray determines the x marginal, and d+1 further projections with distinct normals proportional to (t_i,1) determine every mixed moment ∫x^k y 1_K for k≤d. For each k use the (k+1)-st moments of t_i x+y, subtract t_i^(k+1)∫x^(k+1)1_K known from the vertical view, and interpolate the resulting polynomial in t of degree ≤k. Its top coefficient is (k+1)∫x^k y 1_K. For bounded support, the same reconstruction is Lipschitz in the L¹ errors of the profiles, with constants depending on support, d, and the chosen slopes. The statement is equally valid for compactly supported signed differences of indicators.

## Nonlinear midpoint stability

Let K,L be convex bodies in B_R of areas ≥A₀>0, with vertical length profiles ℓ and midpoint functions c. For an exact degree-d polynomial midpoint, the Gram system G_(ij)=∫x^(i+j)ℓ(x)dx, r_k=∫x^k y 1_K, gives its coefficients by Gβ=r. Indeed the inner first moment of a chord is c(x)ℓ(x). Uniform invertibility follows by compactness: otherwise take normalized coefficient vectors with a convergent subsequence and densities 0≤ℓ≤2R converging weak-* in L∞ on [−R,R]. The limiting squared nonzero polynomial integrates to zero against a density of mass ≥A₀, impossible because its zero set is finite. Perturbation of moments gives coefficient error O(ε), and integrating the fibre difference ≤|Δℓ|+2|Δc| yields |K△L|=O(ε). This needs no affine slope cone or reflection choice.

For arbitrary midpoints, the same Gram system reconstructs the degree-d weighted L² projection p of c. Put δ²=∫|c−p|²ℓ. Replacing c by p but keeping ℓ costs at most ∫2 min(ℓ,|c−p|) in area (the replacement need not be convex). On a support interval of width W, concavity yields ℓ(x) at least the tent from its maximum M to endpoints of height zero. For 0<h<M the region ℓ≤h has length ≤Wh/M, so its contribution is ≤2Wh²/M. Elsewhere Cauchy–Schwarz bounds the contribution by 2δ[(W/M)(1+log(M/h))]^(1/2), using the integral of the reciprocal of the tent clipped below at h. Taking h of order √δ as δ→0 gives modelling error O_{R,A₀}(δ√(1+|log δ|)) per body; at δ=0 the error is zero. The full bound is this modelling error for each body plus O(ε) for comparing the reconstructed replacements. No claim this modelling-error rate or direction count is optimal.

## Opposite orientations: failure with two profiles and repair by mixed moments

Let E agree with K outside finitely many one-sided clipped rectangular patches with disjoint x-projection intervals. Assume equal vertical X-rays. In each active x fibre let v(x) be the length removed (equal to length added). For a lower clipped graph the exchange moment ∫y(1_E−1_K)dy≥v(x)²; for an upper graph it is ≤−v(x)². This follows by putting each changed length next to the graph boundary to minimize the correctly oriented surplus.

The two marginal profiles by themselves do not glue opposite orientations. For instance K={0≤x≤3, x−2≤y≤x}, with patches x∈(0.4,0.6) and x∈(2.4,2.6), both with y∈(0,1). Exchange the equal y-bands (0,1/4) and (3/4,1) inside those patches: remove the bottom band on the left and the top on the right, and add their complementary bands. Both profiles are unchanged because each moved rectangle cancels by row and column with one of its translated copies. In the four-cell, disjoint-row/disjoint-column model with nonzero signed mass in each cell, four active cells are minimal: a nonzero signed cell matrix with all row/column sums zero has a cycle in its bipartite support graph. The Fourier transform of this rectangular switch is the common rectangle transform times the product of two translation differences. Thus every extra non-axis direction detects this specific switch: neither translation difference is identically zero along that Fourier slice.

Suppose a nonzero degree-d polynomial q has positive sign on lower and negative sign on upper fibres (or vice versa after multiplying by −1). The same projection reconstruction above reads out the single moment Δ=∫q(x)y(1_E−1_K), and Δ≥∫|q(x)|v(x)². Hence matching these profiles implies v=0 a.e., even if the patches' y ranges overlap. Any finitely many orientation changes along x admit q=±∏(x−a_j) with simple roots at the transitions a_j. One orientation change needs three profiles, e.g. x, y, x+y since 2xy=(x+y)²−x²−y².

With bounded fibre height, if Δ≤ε and |q| is bounded below by a positive constant on the active x domain, area error is O(√ε). Otherwise remove t-neighborhoods of the finitely many roots (error O(t)), and apply Cauchy–Schwarz to ∫v on the remainder with reciprocal weight 1/|q|. Simple roots give O(√(ε(1+|log ε|))); if maximum root multiplicity is k>1 the choice t=ε^(1/(k+1)) gives O(ε^(1/(k+1))). These bounds keep the vertical X-ray equality exact and the support, polynomial and patch geometry fixed. They do not imply global determination against competitors unrestricted outside the patches.

## Transfer boundary

The exact moment exchange works on continuous or lattice fibres and exposes a hidden mixed observable where independent margins cancel. This does not transfer a prime distribution estimate or a rectangle decision-tree lower bound without supplying that problem's admissible observations and geometry. See [Lean discrete arithmetic](OneSidedMoment.lean) for the separated-support gap only, not the continuous geometry.

## Verification

The two theorems in the linked Lean file ran without errors on Lean 4.19.0, commit 6caaee842e94, SHA-256 effabc55f3f864f3d83fd24590fe243188cbd6c820b0cfdc87114d7c628b06fa. They check only the discrete separated-support moment bound, not polynomial reconstruction, continuous stability, or patch geometry.
