# Goldbach cofactor catalog: balanced composite slices and a mixed-divisor obstruction

Proof-side audit of the completed Cloud cofactor continuation, with an
independent exact replay and one supplementary slice. In the actual
central lambda=1 sum of the [signed cofactor switch](../signed-cofactor-switch/README.md),
keep k,q in [a√N,b√N], the original k>alpha, the reduced-residue gate,
and 1≤N−kq≤y with the same prefix y. No average over the even target N.
This is hand mathematics, not Lean or a candidate-supply theorem.

Write L=log N. For fixed j≥2 and fixed C>1, let B_j be central factors
that are products of j distinct primes with largest/smallest at most C.
Each constituent prime is ≍N^(1/(2j)); elementary upper prime counting
therefore gives |B_j| ≪ √N/L^j. The original absolute weight per pair
is at most L².

- Both factors in B_2 cost O(N/L²) by counting ordered pairs.
- If one factor is in B_j with fixed j≥3, fix that factor k. The
  complement n runs in the reduced progression N mod k; the prime
  part has total logarithmic weight O(N/φ(k))=O(√N) by the
  [Brun–Titchmarsh bound](https://arxiv.org/pdf/1201.1777).
  Multiply by O(L) and sum over B_j to get O(N/L^(j−1)).
  Exchanging the roles in the upper bound keeps the original event:
  throughout the comparable rectangle both factors exceed alpha for
  sufficiently large N, and both possible logarithmic weights are ≤L.
  Proper prime powers are negligible: O(√N L) complements n, each
  with at most N^epsilon divisor choices and log² weight. These bounds
  also apply without restriction to equal Möbius signs.
- One additional case follows from the [prime-pair sieve](../central-prime-pair-strip/README.md):
  one factor k∈B_2 and the other factor r prime, without requiring a
  thin strip. For fixed k, r and N−kr must both be prime. On a length
  O(√N) interval use the same sieve with R=Y^(1/20); all the prime
  factors of k are ≍N^(1/4), hence no sieve prime divides k. Root
  count, weighted Euler-product lower bound and remainder are
  unchanged. Per k there are O(√N loglog(3N)/L²) eligible prime
  complements. Summing over B_2 and multiplying by L² gives
  O(N loglog(3N)/L²). For the small complements and proper powers a
  fixed N−n admits O(N^epsilon) ordered divisors, again negligible.
  This extra slice does not rely on opposite-sign log cancellation.

## Reinforcing unbalanced semiprimes

Take sufficiently large distinct primes 7<p<t<2p and m=35pt, N=m+3.
There are infinitely many such pairs by Bertrand's postulate. Exactly
5p,7p,5t,7t are divisors in [√N/2,2√N] for large p: the smallest and
largest of these clear the two endpoints uniformly for 1<t/p<2,
while all other divisors are bounded or of orders p with coefficient
1 or 35, or are of order p². More explicitly, ratios for the other
order-p divisors p,t are ≤√(2/35)<1/2, whereas those for 35p,35t are
≥√(35/2)>2. The four central divisors are squarefree, have Möbius
value +1, and have relatively prime complements. Also gcd(m,N)=1
and the prime prefix retains n=3 whenever y≥3. Their product is m².
Consequently the exact contribution from these four lambda=1 rows
at this fixed complement is −2Λ(3)log(m). Full divisor cancellation
would require divisors outside the central rectangle. This is not
an asymptotic lower bound across complements, nor does it rule out
cancellation against other cofactor pieces of the original expression.

The next open estimate still has to compare different complements
with the signed arithmetic weights. No supply or finite threshold
implied. Replay checks only the finite divisor arithmetic in the
obstruction. The analytic inputs are classical; no novelty claim.
