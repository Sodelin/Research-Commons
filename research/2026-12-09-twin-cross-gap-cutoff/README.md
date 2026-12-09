# What the small cross-gap rule buys

December 9, 2026. Elementary hand proof; no Lean or novelty claim. This is an upper bound on one double-semiprime band, not on all non-twins and not a positive twin-prime lower bound.

Let X≥2 and 3≤z≤√(X+1). Count even centers m≤X whose two arms have a factorization m−1, m+1 as products of two odd integers each ≥z. For each represented row sort the factors a≤b≤c≤d. By the [cross-order rule](https://github.com/Sodelin/Research-Commons/blob/e01128cc4eb5e14569f918b8516f66f4859cd7a4/research/2026-12-09-focused-1315-residue-slices-and-factor-determinant/README.md), the arms pair as ad and bc, with no factor shared, so H=(b−a)/2 and K=(d−c)/2 satisfy 1≤H<K and aK−cH=σ with σ=±1. The cross-order proof uses only oddness, the gap 2 and both products' positivity; it does not require the factors to be prime.

**Claim.** If the smaller cross half-gap H≤A, the number of represented centers is O(XA/z + XA²/z²), with an absolute constant. In particular, if 1≤A≤z, it is O(XA/z).

**Proof.** The two upper bounds ac≤bc≤X+1 and c≤(X+1)/z give
K=(cH+σ)/a≤(X+1)H/z²+1/z≪XH/z².
For fixed H,K,σ the equation implies gcd(H,K)=1 and fixes a modulo H. Also
ac=(a²K−σa)/H≥(2/3)a²K/H
since a≥3 and K≥1. Thus a≪√(XH/K), so there are at most O(1+√(X/(HK))) possible a. Each determines c, b, d and m. Sum up to K≪XH/z²: per H this costs O(XH/z²+X/z), using Σ_{k≤Y}k^(-1/2)≤2√Y. Sum over H≤A. Multiple representations can only make this upper bound on centers easier. □

**Payoff.** For the cube-root rough model take z=X^(1/3). We may remove the entire band H≤z/(log X)^(2+ε) from a double-semiprime contribution at a cost o(X/log² X), for any fixed ε>0. This is a cross-arm comparison of the two smaller factors (a and b), not the gap between the factors making up either individual arm. It does not rely on a four-prime sieve. It does not control H comparable to z or larger, or the prime–semiprime competitors. In particular this does not by itself tighten a global twin lower bound, and an upper bound on double-semiprimes is not automatically helpful in a signed argument that *adds* their count.
