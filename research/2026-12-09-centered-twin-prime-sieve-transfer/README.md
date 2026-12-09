# Start outside the pair: a centered twin-prime transfer test

Dec. 9, 2026. A scoped bridge out of the [finite-overlap work](https://github.com/Sodelin/Research-Commons/blob/87ebaa2a2a5176d6f7f4b996b95d2933d72c81e8/research/2026-12-09-what-tomography-transfers-to-offsets/README.md), not a claim of new sieve theory or a resolution of twin primes.

## Shared arithmetic structure from one center

Let m be the integer midpoint of m−1 and m+1. The two divisibility tests are the roots of m²−1 modulo each prime: m≡±1, one forbidden residue at 2 and two at every odd prime. Both roots are exchanged by m↦−m. If a wheel period W is a product of already used primes and a new odd prime ℓ does not divide W, the ℓ lifts of a residue b modulo W are b+tW for t mod ℓ. Exactly two lifts of each admissible b are removed, at t=(±1−b)W⁻¹ mod ℓ. Thus the period grows by ℓ and the admissible residue count grows by ℓ−2. The two forbidden phases differ by 2W⁻¹ mod ℓ, up to sign. This is an exact shared update, and counts whole periods without checking each candidate. The boundary of a partial period and the actual prime subset are additional information. A growing wheel period is not the same hypothesis as the repeated grammar blocks of our substitution algorithms, and gives no transfer of their complexity exponents by itself.

## Exact next target: a signed one-center count

Take m in a chosen large interval with 1<m−1≤m+1≤Y, and retain m if neither m−1 nor m+1 has a prime factor at most z=floor(Y^(1/3)). Then each surviving neighbor is a prime P or a product S of **exactly two** primes counting multiplicity: three remaining factors would give a number above Y. For retained m, put λ(n)=(-1)^(number of prime factors of n, with multiplicity). Then
```
1_(both prime)=(1−λ(m−1))(1−λ(m+1))/4.
C = Σ_surviving m [λ(m−1)+λ(m+1)] = 2(#SS−#PP).
#PP ≥ max(0,−C/2).
```
A strictly negative C on arbitrarily large, escaping intervals would therefore suffice for infinitely many twins. This is sufficient but not necessary. The product sign λ(m²−1) alone does not separate PP from SS: both give +1. Even though the condition is written at one polynomial input, the information about how the two factors divide the large prime factors still matters. This elementary finite identity illustrates the [parity obstruction in sieve theory](https://terrytao.wordpress.com/2014/11/21/a-general-parity-problem-obstruction/); it supplies a falsifiable target for the method, not an estimate for C.

## Exact finite checks

A smallest-prime-factor table verified every surviving neighbor is P or S, and produced the following counts in [ceil(X/2),X] with Y=X+1. These are finite counts obtained using the actual factorizations, not a proof or a substitute for a bound on C.

| X | z | PP | PS | SP | SS | C |
|---:|---:|---:|---:|---:|---:|---:|
| 10000 | 21 | 79 | 44 | 48 | 26 | -106 |
| 100000 | 46 | 519 | 335 | 306 | 180 | -678 |
| 1000000 | 100 | 3604 | 2296 | 2336 | 1470 | -4268 |
| 2000000 | 125 | 6702 | 4100 | 4111 | 2721 | -7962 |

**Research gate.** Try to bound the actual signed imbalance (or use an equivalent statistic that separates PP from SS) without already factoring all the survivors. Pair-residue density, a common divisor, or exact agreement on finitely many cutoff tests does not meet this gate.
