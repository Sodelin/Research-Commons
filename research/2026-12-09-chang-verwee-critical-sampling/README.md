# What changes when the sampling class changes: critical prime endings and even-parameter square sampling

December 9, 2026. Hand results developed and independently audited with substantive AI assistance in ChatGPT under the Research Commons steward’s direction. Exact scope only; no Lean, external-referee, priority or VibeMathed claim. The sources of the two companion frameworks are [Problem 3 and its all-radix prime extension](https://github.com/Sodelin/Research-Commons/blob/c2f312cd375f0c4c13480ff41e50648bd5c5e98c/research/2026-12-09-chang-verwee-all-radix-prime-laws/README.md) and [the first polynomial-sampling note](https://github.com/Sodelin/Research-Commons/blob/b4e0387063724079d8696cbc63239c94826ab494/research/2026-12-09-chang-verwee-polynomial-sampling/README.md).

## 1. Growing terminal words in the reducible (B,−1) family

Fix radix B≥2 and write \(L=\lfloor\log_{B²}X\rfloor\), \(σ_B²=(B²-1)/6\). Let q≤(log X)^C, (r,q)=1, and W be a complete low ending with digit length m≤C' log_B L. Write q_B for the largest divisor of q using only primes dividing B. Uniformly over these parameters:

* If \(m≤(1/2-ε)\log_B L\) for any fixed ε>0, or if \(q_B=o(\sqrt L)\), then the relative prime frequency of W in p≡r mod q is \(B^{-m}(1+o(1))\).
* If \(q_B=O(\sqrt L)\), the factor replacing 1 where necessary is the explicit Gaussian lattice average below.
* The first exponent 1/2 cannot be increased uniformly with an unrestricted polylogarithmic modulus range: for every fixed ε>0, suitable reduced classes at \(q=B^m\), \(m=\lceil(1/2+ε)\log_B L\rceil\), have frequency \(o(B^{-m})\) for W=0^m. This does not say that all long words, or those in a fixed reduced progression, lose the expected frequency.

### Relative error, with the compatible progression retained

Keep the exact sectors of the earlier proof: A=B+1, C_W is the weight-value of W, \(L_0=B^{m+1}\), \(M=B^{m+v+2}\) with even v≥0, and labels j∈{1,…,B−1}. In the sector the signed target t specifies the congruence
\[
Ap+t-AC_W\equiv L_0(jB^v-1)\pmod M.
\]
Truncate at \(V=O(\log L)\), \(T=O(\sqrt{L\log L})\), increasing the constants as needed for the **relative** main term. Indeed possible u are O_B(X/B^m), the integer tail estimates are O_B((X/B^m)L^−K+1) with arbitrarily large fixed K, and the early range after the affine shift is polynomial in L. Uniform prime progression normalization uses \(Q'=\operatorname{lcm}(q,M)\), still polylogarithmic. The previous independent middle-digit argument, exponential-sum error and local law persist uniformly for these shifts, because |t−AC_W| is only polylogarithmic. Retain \(E=O(L^{ν-1}\log L)\) uniformly per allowed target for any fixed 0<ν<1/2.

Let g=gcd(q,M), D=lcm(g,rad(B)), and \(ρ=φ(q)/φ(Q')\). Allowed t are a union of K≤rad(B) classes modulo D, obtained by compatibility mod g and unit requirements at primes dividing B. The exact count of lifts gives \(K/D=1/(Mρ)\). Also \(ρ≤\min(1,C_Bg/M)\), by the product formula for φ (new prime factors of B contribute only a fixed factor). Each progression contributes Gaussian mass \(1/D+O_B(L^{-1/2})\) when compared to its integral, uniformly in its position and D. The actual weighted local error is \(O_B(E(T/M+ρ))\): there are at most K(O(T/D)+1) targets, and \(ρK/D=1/M\). After summing the v,j sectors, relative error on replacing the Gaussian lattice sums by their density is
\[
O_B\left(T E+(L^{-1/2}+E)B^m\sum_{v<V,\, v\,\mathrm{even}}ρ_v\right)+o(1).
\]
The weighted sum is bounded both by \(O(B^m\log L)\) and by \(O_B(q_B)\), the latter from \(ρ_v≤C_B q_B/M\) and a geometric sum. The two stated uniform regimes follow. This is why a long word is not intrinsically biased: a progression only probes the signed digit sum on a lattice, and the B-primary part, not the whole prime modulus, controls lattice spacing.

### Exact critical profile

For D comparable to sqrt L, retain the Gaussian sum rather than averaging it away. Define
\[
Θ_B(λ,η)=\frac{λ}{\sqrt{2π}σ_B}\sum_{z\in\mathbb Z}\exp(-λ²(z+η)²/(2σ_B²)),
\]
with value 1 at λ=0 by the uniform Riemann-sum limit. For each sector let \(\mathcal T\) be the allowed K classes modulo D. Its contribution to the frequency divided by \(B^{-m}\) is
\[
\frac{A B^m}{M}\frac1K\sum_{t_0\in\mathcal T}Θ_B(D/\sqrt L,t_0/D).
\]
Sum over the retained v,j (or extend by a negligible geometric tail). The error is uniformly o(1) when q_B=O(sqrt L), by the same weighted local estimates and the fact that the Gaussian sum is now exact rather than replaced by its average. The total mass of the sector weights is 1. If q=B^h≤B^(m+1) and h≥1, all sectors have D=q and phase \(t_0=A(C_W-r)\bmod q\), so this simplifies to a single \(Θ_B(q/\sqrt L,t_0/q)+o(1)\). This is a limit along the specified phase; it is not a blanket assertion that every sequence of phases converges.

### No logarithmic loss for pure B-power progressions

If q=B^h with h=O(log L), the relative law also holds whenever \(B^m=o(\sqrt L)\), even if q is much larger than sqrt L. To see this, write k=m+v+2 and F=A(C_W-r)−B^(m+1). For k≤h, ρ=1 and the allowed classes are \(t≡F+jB^{k-1}\pmod{B^k}\). Across different v,j these classes are disjoint, because v_B(t−F)=k−1 and j is the next full base-B digit. Among large k with B^k>B sqrt L their union lies in a single progression of spacing at least sqrt L given by the smallest such k. Thus the **total**, not per-sector, Gaussian mass of this tail is O(1/sqrt L), and its ordinary geometric main term is the same size. Smaller B^k have Gaussian discrepancy at most \(O_B(B^{-k}\exp(-c_BL/B^{2k}))\) by Gaussian Poisson summation. The geometric sum of those bounds is O_B(1/sqrt L). For k>h all targets are in the same class mod q, with ρ=q/M; their combined Gaussian error is O_B(1/sqrt L) by either the Riemann-sum bound or the same Poisson bound (also q=1). The local analysis errors are controlled by the preceding estimates, since B^m log L times E is o(1) in this range. We make no analogous no-log assertion for arbitrary mixed-primary modulus here.

Poisson summation also gives \(Θ_B(λ,1/2)=1+2\sum_{n≥1}(-1)^n e^{-2π²σ_B²n²/λ²}<1\) for λ>0, by strict alternating decrease. A critical phase approaching a half-grid point therefore yields a genuinely different constant, not just failure of an estimate to prove convergence to one.

### Sharp failure beyond the half-log scale

For W=0^m, q=B^m, choose r by \(-Ar\equiv t_0\pmod q\), with \(t_0=q/2+1\) for even B (m≥2), or \(t_0=(q-1)/2\) for odd B. These are units modulo q. The exact sector forces |t|≥q/2−1. In a containing independent digit box Hoeffding bounds the number of possible tails by \(O_B((X/B^m)\exp(-c_B L^{2ε}))\); this is negligible even relative to \(B^{-m}π(X;q,r)\) by Siegel–Walfisz. No asymptotic extrapolation from digit histograms is used.

## 2. Recovering an exact polynomial law even when a is even in Problem 2

In the separate quadratic \(g=(2,a)\) with even a, the [compact proof](https://github.com/Sodelin/Research-Commons/blob/7eccbd148a5aba39e28eb6becb0cd5000178c8f1/research/2026-12-09-chang-verwee-problem2/README.md) splits the group as \(G_0×\mathbb Z_2\), the latter coordinate being n itself. For a nonconstant integer polynomial F with positive leading coefficient, evaluated over integer arguments k≥1, the exact limiting law of any fixed terminal window W is
\[
(\mathrm{Haar}_{G_0}\times F_*\mathrm{Haar}_{\mathbb Z_2})(W).
\]
Indeed a character nontrivial on G₀ has irrational phase even after adding the dyadic phase, hence along F(k) averages to zero by [Weyl](https://doi.org/10.1007/BF01475864). Pure local characters average exactly as F applied to uniform residues. The pushforward is absolutely continuous: for a∈Z₂ with F′(a)≠0 let s=v₂(F′(a)) and take r>s. On a+2^rZ₂ the normalized map is Ux+2P(x) for odd U and integral polynomial P, by the binomial expansion. It is an isometric bijection of Z₂ (unique inverse by contraction), so scaled Haar is carried to scaled Haar of an open ball. Cover points with F′≠0 by countably many disjoint dyadic balls of this form, and ignore the finite critical set. Thus the previous null-boundary theorem applies under the new measure too.

For squares this local measure is explicit. Haar x with v₂(x)=j has mass 2^(-j−1); conditional on that, its square is Haar on \(2^{2j}(1+8\mathbb Z_2)\) after scaling the unit group (odd squares are exactly 1+8Z₂, by Hensel or induction on congruences). The Haar mass of that set is 2^(−2j−3). So the square distribution has density 2^(j+2) on that set, zero off the union up to a null set. Integrate the density over a fixed terminal window to get the frequency. 

For instance, at a=2 the low-first word (1,0,0,0,0) is legal and fixes n≡1 mod8: all weights from H₆ onward are divisible by 8, as H₆=120, H₇=328 and the recurrence propagates divisibility. Hence its frequency among squares is \(4β^{-5}\), β=1+sqrt 3. For (1,1,0,0,0), the congruence is instead 3 mod8 and the square frequency is zero. This recovers a positive even-parameter law and a negative control, rather than pretending squares inherit the prime weighting. It does not transfer the Problem 3 signed-digit local theorem to polynomial samples.
