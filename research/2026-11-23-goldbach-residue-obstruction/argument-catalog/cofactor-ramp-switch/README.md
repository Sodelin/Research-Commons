# Goldbach: a pointwise estimate for the actual cofactor ramp

An unconditional hand estimate for **one part of the actual signed long-divisor sum**, uniform in the prime prefix and at each fixed even target. It is not a bound on the centered prime–Möbius discrepancy or the common plateau and does not prove Goldbach.

Write L=log N and A=√N/L^K with sufficiently large fixed K. Fix any 0≤Y≤N−1. For cofactor integers A<j≤2A put W(j)=(j−A)/A, the averaged moving-cut weight from the [ramp note](../adaptive-cutoff/README.md). The result below also works for any weight on this cofactor interval of bounded sup norm and bounded total variation, with constants uniform under those bounds. In [Huang–Li v2, (18)](https://arxiv.org/html/2005.03811v2), keep [Moya's strict moving endpoint](https://zenodo.org/records/21939906). On the ramp, the actual term is exactly

    −Σ_(A<j≤2A) μ(j) log(j) W(j)
        Σ_(1≤n≤Y, n<N, j|(N−n)) Λ(n) μ²((N−n)/j) 1_(((N−n)/j,j)=1).

Indeed m=N−n=kj and μ(m)μ(k)=μ(j)μ²(k)1_((k,j)=1). The moving condition is j>α before averaging; the logarithm is −log j. No other averaging over N is used. The displayed signed expression is O(N/log N) for sufficiently large K, uniformly in Y and N (and a prescribed log power can be obtained by adjusting fixed truncation exponents and K).

## Proof

Let D=L³, E=L⁷, round down harmlessly. Truncate μ²(k)=Σ_(d²|k) μ(d) at d≤D while retaining the exact coprimality gate. By bounding each original weight by L², the lost terms total ≪L² Σ_(j~A) Σ_(d>D) N/(j d²) ≪N/L. Expand 1_((k,j)=1)=Σ_(e|k,e|j) μ(e) and truncate e≤E. With the retained d factor bounded by D, this costs at most

    D L² Σ_(E<e≤2A) (A/e+1) N/(Ae)
       ≪ D L²(N/E + N log A/A) = o(N/L).

The remaining modulus is q=j[d²,e] and residue N, because d²,e both divide k. The bound q≤2A L^13 comes from d≤D,e≤E. Nonreduced residues contribute only prime powers of primes dividing N. There are O(log² N) such n; each allows at most τ(N−n) choices of j and only polynomial-logarithmic multiplicity from d,e. Their weighted contribution is o(N/L). For reduced residues ordinary [Bombieri–Vinogradov maximum-prefix form](https://arxiv.org/html/2005.03811v2) removes Λ: each q has at most DE representations by (j,d,e), so choose the ordinary logarithmic saving larger than the DE and log j losses, then K large enough for its modulus range. Uniformly in Y this leaves

    −Y Σ_(d≤D,e≤E) μ(d)μ(e)
        Σ_(j~A,e|j,(j[d²,e],N)=1) μ(j) log(j) W(j)/φ(j[d²,e])

up to O(N/L). This is now a Möbius-only signed sum, not the original shifted Möbius–prime correlation.

For each d,e write j=e m with (m,e)=1 (else μ(j)=0), and B=e[d²,e]. If (B,N)>1 this main term is empty. The exact Euler-factor identity is

    1/φ(Bm) = 1/(φ(B)m) Σ_(ℓ|m,(ℓ,B)=1) μ²(ℓ)/φ(ℓ).

Truncate ℓ at L^C for a sufficiently large fixed C, using Σ_(m~A/e, ℓ|m) 1/m≪1/ℓ. Then the aggregate tail from d,e is ≪DE L Σ_(ℓ>L^C)1/(ℓφ(ℓ))=o(1/L), before Y. For small ℓ, write m=ℓ u. Its Möbius sum has a coprimality restriction (u,eℓN)=1, u≈A/(eℓ), with eℓ polynomial-logarithmic. The uniform coprime-restriction Davenport argument in the [modulus-range note](../modulus-ranges/README.md#density-one-control-is-not-pointwise-control) applies here to the **unshifted variable u**: expand the restriction as convolution with integers supported on primes dividing eℓN; apply [Davenport](https://aif.centre-mersenne.org/item/10.5802/aif.2401.pdf) for supported factors ≤√u-scale, and Rankin-truncate the remainder. For clarity, with fixed Y₀≈A/(eℓ), Rankin exponent 1/loglog N gives reciprocal tail ≪Y₀^(−1/(2 loglog N)) times a fixed power of loglog N; compare primes above and below (log N)² and note eℓN has O(log N) prime factors. Thus arbitrary fixed log savings are uniform in N, with no averaging over N. Partial summation for log(j)W(j)/m, bounded by O(L/(A/e)) in sup and variation on this block (before harmless factorizations), preserves the savings. Summing the at-most polynomial-logarithmic d,e,ℓ choices gives o(N/L). The same proof with larger fixed D,E,C and K gives other fixed log powers.

## What this advances

It isolates the actual cofactor ramp without a hypothesis on the shifted diagonal: squarefree composite structure is retained by switching variables, and the only prime estimate used is ordinary BV within its range. This is an independent estimate for the actual narrow band, not evidence that smoothing supplies cancellation everywhere. The centered progression-average **model contribution on the same ramp has not been bounded here**, and the common plateau remains. Do not subtract the ramp from the signed error until both sides are accounted for. This complements the prior thin top modulus shell and smooth-cofactor removal, without claiming priority.

[Finite checks](https://github.com/Sodelin/Research-Commons/blob/1ad0afc8b5f1d97fe5307f2bf6573542716141bc/research/2026-11-23-goldbach-residue-obstruction/argument-catalog/cofactor-ramp-switch/replay.cjs): 639 integer synthetic-weight fixtures compare the moving split, exact coprime cofactor expansion, and progression-modulus expression. All matched and all tested sums were nonzero. These checks validate the identities, not the analytic asymptotic.

## Addendum: the centered model ramp is also negligible

The previous section left the model ramp unevaluated. It can be bounded separately by reversing the model sum, rather than by the actual cofactor switch. In the progression-average comparator the ramp at fixed m=N−n has A<m/k≤2A, i.e. a single dyadic-order interval m/(2A)≤k<m/A, with weight W(m/k)(−log(m/k)). The coefficient is μ(k)/φ(k) for (k,N)=1. This is an **unshifted Möbius sum in k** at every fixed m, before multiplying by the original Λ(n) μ(m).

Uniformly for N^(1/5)≤B≤N and B≤b≤2B, the partial sum Σ_(B<k≤b,(k,N)=1) μ(k)/φ(k) has arbitrary log savings. Expand 1/φ(k)=k⁻¹Σ_(d|k) μ²(d)/φ(d), truncate d at L^C using Σ_(k~B,d|k)1/k≪1/d, and for small d substitute k=d u. The same uniform coprime-restricted Möbius argument above, followed by partial summation of 1/u, handles (u,dN)=1; d is only polynomial-logarithmic. The tail Σ_(d>L^C)1/(dφ(d)) beats the desired fixed log power by choosing C large. For m≥N^(3/4), B=m/(2A)≥N^(1/5) for large N, so Abel summation of the ramp's O(log N) bounded-variation weight gives an arbitrarily small log-power estimate per m. For m<N^(3/4), the unweighted absolute dyadic reciprocal-φ mass is O(1) (same divisor expansion with all d); treat B<1 separately, so the trivial Λ(n) and log weights cost O(N^(3/4) log² N). This proves the model ramp is also O(N/log N), uniformly in the prime prefix. Endpoint equalities in the dyadic interval alter only its one-sided limit convention; the same prefix bound handles them.

Consequently the **entire centered ramp** can be removed at fixed N to this precision. The **common plateau** m/k≥2A remains: its divisor intervals are not uniformly large away from zero, and the signed comparison there is still the analytic issue. No transfer of this narrow-band proof to that plateau or to the full conjecture is asserted.
