# A fixed-fraction top shell can be removed from the signed Goldbach comparison

*Dot hand audit for the Research Commons argument catalogue, December 6, 2026. This is an unconditional bound on an explicitly localized part of the corrected long term. It is not a Goldbach proof, an estimate for the full signed discrepancy, a Lean result, or a priority claim.*

Fix constants \(0<c<1\), \(s>0\), an even target \(N\), \(L=\log N\), \(\alpha=\sqrt N/L^K\) with a sufficiently large fixed \(K=K(s)\), and \(Q=N/\alpha\). In the long-divisor term of [Huang–Li, equation (18)](https://arxiv.org/html/2005.03811v2), retain [Moya's strict moving endpoint](https://zenodo.org/records/21939906) \(1\le n<N-\alpha k\), and keep \((k,N)=1\). Restrict to the top shell \(cQ<k<Q\). Impose any further initial prefix \(n\le Y\). **The actual sum and its centered progression-average comparison are each \(O_{c,s}(NL^{-s})\), uniformly in \(Y\), at each target.** The cutoff must allow the ordinary Bombieri–Vinogradov range with room for the fixed logarithmic truncations; the assertion is not for an arbitrary \(K\). Both estimates below use signs. The smaller [absolute shell bound](../primorial-margin/TOP-SHELL.md) is not new.

## Actual contribution: a moving prefix in the switched cofactor

For a true division set \(j=(N-n)/k\). The shell and moving cut are exactly
```
α < j < α/c,       n ≤ Y,       1 ≤ n < N − cQ j,       j | (N−n).
```
The upper condition \(k<Q\) then follows from \(j>\alpha\) and \(n>0\). For coprime rows the coefficients are exactly \(-\mu(j)\mu^2(k)1_{(j,k)=1}\log j\), times \(\Lambda(n)\). As in the [prior fixed-cofactor ramp audit](../cofactor-ramp-switch/README.md), removing the original gate \((k,N)=1\) costs \(O_\epsilon(N^\epsilon L^4)\): any excluded actual prime power \(n\) has prime base dividing \(N\), and each \(n\) has at most \(\tau(N-n)\) possible divisions. The shell-specific new weight is the monotone integer prefix length \(T(j)=\max(0,\min(\lfloor Y\rfloor,\lceil N-cQj\rceil-1))\), not a fixed prefix length.

Expand \(\mu^2(k)=\sum_{d^2\mid k}\mu(d)\) and \(1_{(j,k)=1}=\sum_{e\mid(j,k)}\mu(e)\). Truncate at \(D=L^{s+6}\), \(E=L^{2s+20}\) (integer floors are harmless). The squarefree tail before opening the coprimality is \(O_c(NL^2/D)\): for each \(j\asymp_c\alpha\), there are at most \(N/(jd^2)\) positive \(k\)'s per \(d\). The coprimality tail after truncation is
```
O_c(D L² (N/E + N log(2α)/α)),
```
by bounding the number of eligible \(j\)'s with \(e\mid j\) by \(O_c(\alpha/e+1)\) and counting \(e\mid k\). Each remaining modulus is \(q=j[d^2,e]\), \(e\mid j\), and each \(q\) has at most \(DE\) representations. Nonreduced prime powers are negligible as above with an extra \(DE\) factor. Ordinary maximal-prefix Bombieri–Vinogradov [Sedunova, Theorem 1.1](https://www.numdam.org/item/JTNB_2019__31_3_635_0.pdf#page=3) replaces the prime mass on this reduced residue by \(T(j)/\varphi(j[d^2,e])\), uniformly for the true \(T(j)\). Choose its log saving to absorb \(DE\log N\); then choose \(K\) to put \(q\ll_c\alpha D^2E\) in the allowed range.

For each fixed \(d,e\), write \(j=em\) with \((m,e)=1\), else \(\mu(j)=0\), and \(B=e[d^2,e]\). The identity
```
1/φ(Bm) = (1/(φ(B)m)) Σ_{ℓ|m, (ℓ,B)=1} μ²(ℓ)/φ(ℓ)
```
holds without assuming \((B,m)=1\). Truncate \(\ell\) at a sufficiently large fixed power of \(L\), using the absolute tail \(\sum_{\ell>R}1/(\ell\varphi(\ell))\ll R^{-1/2}\) and harmonic progression bound \(\sum_{m\asymp_c\alpha/e,\ell\mid m}1/m\ll_c1/\ell\). On each retained term write \(m=\ell u\) and use coprime-restricted Davenport on the unshifted \(\mu(u)\), as in the [modulus-range proof](../modulus-ranges/README.md#density-one-control-is-not-pointwise-control). It applies with excluded primes dividing \(e\ell N\), uniformly at the power-of-\(N\) scale in use. The uniformity follows by convolving with integers supported on those primes, applying [Davenport](https://aif.centre-mersenne.org/item/10.5802/aif.2401.pdf) up to the square root of the length for the supported factor, and Rankin bounding the reciprocal tail with exponent \(1/\log\log N\). Partial summation works unchanged: \(T(e\ell u)\) is monotone bounded by \(N\), so the sup norm plus total variation of the combined weight \(T(e\ell u)\log(e\ell u)/u\) is \(O_c(NL/U_0)\) on \(u\asymp U_0=\alpha/(e\ell)\). Arbitrary fixed log savings absorb all polynomial-logarithmic multiplicities. This proves the actual bound.

## Progression-average contribution: reverse the finite sums

For each fixed \(n\le Y\), put \(m=N-n\). Its remaining signed multiplier is the sum of \(\mu(k)\log(k/m)/\varphi(k)\) over \(cQ<k<\min(Q,m/\alpha)\), \((k,N)=1\). An empty interval contributes zero. Expand the same reciprocal-totient identity with \(B=1\), truncate \(\ell\) as above, and use coprime-restricted Davenport after \(k=\ell u\), now at scale \(Q/\ell\). The additional log is bounded by \(L\) and has variation \(O_c(1)\) on the shell; all possible strict prefix endpoints are allowed. Thus this multiplier is \(O_{c,s}(L^{-s})\) uniformly in \(n\), and \(\sum_{n\le N}\Lambda(n)\ll N\) gives the modeled bound. Neither bound averages over targets.

Taking \(c<1/2\) reaches some true cofactor values \(j>2\alpha\), i.e. part of the former common plateau if one averaged cutoffs in \([\alpha,2\alpha]\). It does not remove the rest of the plateau or the discarded bulk \(k\le cQ\). Taking \(c\to0\) with \(N\) requires uniform control on the enlarged cofactor range and cannot be inferred. The contribution attaches only to the missing analytic comparison in the [proof assembly](../proof-assembly/README.md); the full pointwise supply estimate and finite-coverage interface are unchanged. Compare differently scoped [Cantarini weighted averages](https://arxiv.org/abs/2607.09110).

Standalone `node replay.cjs` verified strict moving endpoints, the exact switched coefficient, and finite model summation order in 3,672 tests: 151,632 actual terms, 33,120 actual terms above \(2\alpha\), and 3,672,137 model entries. These are finite identity checks, not analytic verification.
