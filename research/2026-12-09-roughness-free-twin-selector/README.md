# Roughness-free selectors for twin primes with a global leakage bound

December 9, 2026. Nolan asked what intrinsic feature reveals a twin row without first calculating all the divisors in the interval. An exact characterization and an unconditional bound on the error of a smoothed aggregate follow. No positive weighted lower estimate, novelty, or Lean check is claimed.

## Exact selectors, with no cube-root cutoff

Use even centers m=2t, t≥2, and Q(t)=(2t−1)(2t+1). Both factors are >1 and coprime. Write τ for divisor count, Ω for prime factors counted with multiplicity, and ω for distinct prime factors. The exact twin predicate is

    τ(Q(t))=4, equivalently Ω(Q(t))=2.

Indeed τ is multiplicative on coprime arguments and each side has at least two divisors, attaining two exactly when prime. Equivalently each side requires at least one prime factor, and the whole product attains the budget two exactly when each side is prime. Both statements include all even centers, not just rough survivors. For example 11·13 has four divisors, while 23·25 has six.

## Use the whole weighted sum instead of enumerating false rows

Let t range over (X,2X], let N₂(X) be its exact twin count, and put L=log log X. For 0<r≤1 define

    F_X(r)=sum_(X<t≤2X) r^(Ω(Q(t))−2).

Every twin has weight one; the other rows are nonnegative leakage. Uniformly for 0<r≤1/L, we have

    0 ≤ F_X(r)−N₂(X) ≪ r L³ X/(log X)².

Proof: use r₀=1/L. The function f(n)=r₀^Ω(n) satisfies the uniform nonnegative multiplicative hypotheses in [Nair–Tenenbaum, Short sums of certain arithmetic functions, Theorem 1 / Corollary 3](https://tenenb.perso.math.cnrs.fr/PPP/ShortSums.pdf#page=7) with fixed A,B>1 since f≤1 and is multiplicative. The two fixed linear forms 2t±1 are coprime and have no common fixed divisor in their product; at odd primes their roots are distinct, with exactly one lift on each arm per prime-power modulus. The product sieve density contributes O((log X)^(-2)); the two Euler factors for the nonnegative sum each contribute at most exp(r₀ sum_(p≤X)1/p+O(1))=O(1). Hence sum_t r₀^Ω(Q(t)) ≪ X/(log X)², uniformly in r₀ at the chosen parameter. On every false row Ω≥3, so r^(Ω−2) ≤ (r/r₀) r₀^(Ω−2) = r r₀^(-3) r₀^Ω. Sum to obtain the bound. The supplier only gave an **upper** bound on a positive weighted correlation.

The same argument applied to f(n)=r₀^ω(n), and τ(Q)≥2^ω(Q), gives for the divisor selector

    0 ≤ sum_(X<t≤2X) (4/τ(Q(t)))^s − N₂(X)
      ≪ 2^(−s) L³ X/(log X)² + √X   when 2^(−s)≤1/L.

The extra term covers false rows with ω(Q)=2: at least one arm must be a nonprime prime power, and the number of all perfect powers through O(X) is O(√X) by summing the k≥2 powers. It is not necessary to classify these rows precisely. Thus r=L^(-4) or s=4 log₂ L leaves only o(X/log²X) leakage. This is an aggregate result without a roughness mask and without a separate divisor calculation on every integer in its proof.

On t-windows of length Y≥X^ε with fixed ε>0 the same supplier gives the Ω error O_ε(r L³ Y/log²X). For the divisor selector, retain O(√X), so the stated relative scale is automatic only for Y≥X^(1/2+ε) with fixed ε. No short-interval positive lower bound is claimed.

## What would close the proposed extension

A genuine positive lower bound F_X(L^(-4))≥c X/log²X for some fixed c>0 along arbitrarily large slabs would now suffice, because the whole false-row mass is smaller by a vanishing factor. A comparable lower bound on the raw correlation sum_t r^Ω(2t−1) r^Ω(2t+1) is at scale r² X/log²X. The cited upper-bound theorem does not provide this. A lower estimate for each separate arm, or an unquantified claim of correlation, does not yield it.

Finite control on actual centers 100002≤m≤200000, even m: integer factorization gives N₂=936; τ(Q)=4 selects exactly those same 936. Ω-layer counts beginning at 2 are 936, 4798, 10801, 13292, 10686. With r=.01, F≈985.0735 (false mass ≈49.0735). With s=7, the divisor weighted sum is ≈974.7282. These values are independent finite sanity checks and not evidence of a weighted prime lower bound at growing scale.
