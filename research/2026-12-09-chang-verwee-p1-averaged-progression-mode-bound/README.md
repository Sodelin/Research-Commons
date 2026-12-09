# P1: an averaged progression range from approximation quality

Dec. 9, 2026. First focused scheduled pass. This hand proof uses the explicitly stated [Maynard–Pandey–Radziwiłł v1, Theorem 1.1](https://arxiv.org/html/2608.14777v1#S1) as an imported preprint result. No independent full proof of that source or Lean replay is asserted. Compare [the previous P1 scope](../2026-12-09-chang-verwee-abc-extension-ladder/README.md).

For a fixed irreducible Pisot-unit companion system of degree L=d+1≥2 and cylinder mass V=β^(−m), assume strict fixed margins in
```
m ≤ c log_β X,   2L c+3L ρ < 1,   c+ρ < 5/24.
```
With s≤X^ρ, sum over moduli the maximum over reduced classes of the absolute error between the prime terminal count and Vπ(X;s,a). The sum is o(VX/log X), uniformly over each complete word in the stated range. This is an averaged theorem, not a pointwise theorem for power-sized moduli.

**Quantitative boundary gate.** Let R be the compact reference tile from the previous P1 proof. Complete block cylinders form its graph-directed cover in the single reference tile, disjoint in measure, with multiplicative volumes. Choose one fixed r-block cylinder U wholly inside int(R), possible by the shrinking diameters and nonempty interior. Any depth-kr cylinder that takes U in a chunk lies wholly in int(R) (the preceding invertible affine map sends int(R) into int(R)). Hence boundary points lie in the remaining cylinders, of total volume |R|(1−|U|/|R|)^k. Take a fixed lower bound 0<σ<1 on the least singular value of each one-block linear map. For δ≤σ^(kr), thickening each residual cylinder by δ costs at most a fixed multiple of its volume by affine pullback into R+B₁. Choosing k in proportion to log(1/δ) gives |(∂R)_δ|≪δ^κ for some κ>0. Thus pre-squeeze smoothing at δ=X^−η has power-small relative mass error, even after the log factor from summing 1/φ(s). Null boundary without a rate alone would not justify this step.

**Frequency packing with quality parameter.** Use the earlier anisotropic smoothing on the arithmetic torus. The relevant stable ellipsoid radius H=X^{O(η)} has O(H^d/V)=M frequencies; their squared Fourier mass is O(V). For each additive AP twist j/s, write α=h(v)+j/s=a/q+ε by Dirichlet with q≤√X and B=max(q,qX|ε|)≤√X. For B∼T, the nonzero vector k=s q h lies in the stable ellipsoid of radius O(sTH), and its sampled phase is within O(sT/X) of an integer. The trace-dual separation bound applied to differences in that ellipsoid gives separation ≫V(sTH)^−d, as well as the corresponding separation from zero for a single nonzero k. Thus occupied bins contain O(M (sT)^L/X) distinct k (or fewer by the trivial cap M after accounting for preimages); each k has X^{o(1)} frequency/denominator preimages, by divisibility of a nonzero lattice coordinate. Splitting around T=X^(1/L)/s and summing dyadic bins gives Σ_h 1/B≪X^{o(1)} M s X^−1/L.

**Prime count.** The imported exponential sum bound and Cauchy–Schwarz give normalized nonzero-mode error for each s and additive twist
```
≪ H^(d/2) X^{o(1)} (s^(1/2) X^(-1/(2L)) + X^(-5/24)).
```
Averaging the twists preserves this bound uniformly in the progression residue. Summing over s≤X^ρ gives a power gain over V exactly in the two strict inequalities above, after choosing η small. For the zero modes use Bombieri–Vinogradov and the quantitative smoothing mass error. Prime-power contributions in the sum over moduli are smaller than the main scale. For unweighting use partial summation, applying the same bounds at endpoints t≥X^(1−ε) for sufficiently small fixed ε within both margins. The early contribution is O(V X^(1−ε) log X), negligible; this avoids losing a relative log factor for every modulus.

For L=3 this gives 6c+9ρ<1, which implies the other constraint c+ρ<5/24, and improves the previous conservative cubic averaged range 7c+9ρ<1. At ρ=0 the new 5/24 constant only improves the uniform general exponent component in degree 2; it does not improve the independent ordinary quadratic c<1/4 special case. Endpoints, pointwise power APs, and verification of the imported preprint are not asserted.
