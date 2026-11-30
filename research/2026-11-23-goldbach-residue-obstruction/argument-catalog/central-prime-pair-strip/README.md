# Goldbach cofactor catalog: the near-diagonal two-prime slice

This isolates a pointwise removable portion of the actual central
`lambda=1` cofactor sum, separate from the opposite-Möbius-sign exchange.
A hand estimate using the classical Selberg sieve, with finite arithmetic
checks. No kernel check or new Goldbach candidate-supply theorem.

Use the notation of [signed cofactor switch](../signed-cofactor-switch/README.md).
Keep N even, the common prime prefix n≤y, the reduced-residue condition,
and the original strict smaller-cofactor bound. Let L=log N. In a fixed
comparable rectangle, restrict both cofactor variables to distinct
primes p,r in [a√N,b√N], with |p−r|≤η√N, where
L^(−K0)≤η≤1 for fixed K0. For large N both factors exceed the
inherited threshold α. The unsigned actual contribution of this slice
is at most
```
O_(a,b,K0)(η N log log(3N)/log N) + O(√N log^3 N).
```
Thus η=L^(−1/2), for example, makes the slice o(N/log N) uniformly
in each even target and the common prefix. This includes targets
192 mod 210 as well as the other even classes. It is not a control of
the progression-average model restricted to some altered population.
The unweighted full-prime contribution is not asserted to cancel.

## Proof

For the two prime factors the exact signed terms reinforce: both Möbius
values are −1, and the two ordered contributions carry positive
logarithms. It is enough to bound the number of ordered pairs with
both r and n=N−pr prime (each pair's weight is at most L²).
For fixed admitted prime p put Y=ceil(2η√N)+2, and use an integer interval
of length Y containing the possible r. Enlarging to this interval only
adds candidates for an upper bound. Respect n>0 and n≤y for the quantity
being bounded; dropping them in the sieve envelope is harmless. Large N
gives log Y comparable to L. For a sieve level R=Y^(1/20), p and r
exceed R, and values 0<n≤R with nonzero Λ are handled separately.
The local forbidden residues of r(N−pr) at a prime ell≤R are
```
{0, N p^(-1) mod ell}.
```
There is one root if ell|N and two otherwise; for ell=2 the root count
is one because N is even. The ordered-prime gcd(p,r)=1 gate continues
to hold for the actual terms (the envelope can only add points).
For squarefree d of small primes, exact CRT gives ν(d)=∏ν(ell)
residues and count Yν(d)/d+O(ν(d)) on any such translated interval.

Apply the [Selberg upper-bound sieve, Theorem 30](https://terrytao.wordpress.com/2015/01/21/254a-notes-4-some-sieve-theory/)
to these excluded roots, with g(ell)=ν(ell)/ell, h(ell)=g/(1−g),
and squarefree support on primes ≤R. Its error is
`sum_(d≤R²) τ₃(d)ν(d) = R^(2+o(1))`, with uniform constants
since ν(ell)≤2. For its denominator J=sum_(d≤R) h(d), take a subproduct
over primes ≤R^c, with c>0 a sufficiently small absolute constant.
Under its product probability proportional to h(d), the expected log d
is sum_(ell≤R^c) g(ell) log ell ≪ c log R, by Chebyshev and partial
summation. Pick c so the expectation is ≤(log R)/2. Markov's inequality
retains at least half the subproduct mass on d≤R. Therefore
```
J^(-1) ≪ ∏_(ell≤R^c) (1−ν(ell)/ell)
       ≪ (log R)^(-2) ∏_(ell|N, ell>2) (ell−1)/(ell−2)
       ≪ (log R)^(-2) log log(3N).
```
The middle step uses Mertens and the convergent correction for two
distinct odd-prime roots. For the last step, primes dividing N up to
L cost O(log L) by Mertens and a convergent correction; primes above L
have reciprocal sum O(1/log L) since at most L/log L can divide N.
The sieve gives O(Y log log(3N)/L²) per p after absorbing the power error.
Summing over O(√N/L) primes p and restoring L² proves the main term.

For any specified n there are at most two ordered decompositions of
N−n as a product of two primes, by unique factorization. Thus all
0<n≤R cost O(R L²) globally, not per p; all proper prime powers
n≤N cost O(√N L³) by the elementary O(√N log N) roster. Both are included.
This argument uses the exact residue count and a uniform interval sieve;
it does not set the varying singular factor to a constant.

## Remaining obligation

The rest of the comparable rectangle can still contain reinforcing
prime-prime terms and, more importantly, terms where one or both
cofactors are composite. This magnitude bound does not produce a
powerful signed cancellation on any fixed-width central rectangle,
and does not advance the candidate-supply or finite-cutoff premise.
No target averaging, no Lean rebuild, no new novelty claim.
The signed cutoff, Moya repair and Cantarini comparison stay as
in the source catalog. The separate Cloud lane is auditing the
same-sign composite portion.

The finite replay verifies CRT root counts and translated interval
remainders only, not the classical sieve theorem or the asymptotic bound.
