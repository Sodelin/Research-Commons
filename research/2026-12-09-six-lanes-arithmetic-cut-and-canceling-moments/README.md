# Six-lane follow-up: arithmetic cuts, canceling moments, and exact replay

December 9, 2026. Hand proofs and finite exact checks; no new Lean checks or proof of twin primes or integer abc.

## P1: adaptive unions of a common stopping partition
1. **A.** Fix stopping atoms with positive masses V_i summing to one. For a given residue, let E_i be actual atom count minus its V_i share of observed prime count, so ΣE_i=0. For any union of mass U, centered Cauchy–Schwarz gives |Σ_S E_i|≤√[U(1−U)](Σ E_i²/V_i)^(1/2).
2. **B.** Sharpness from energy alone is E_i=tV_i(1_S−U). The [previous Bessel and residue orthogonality](https://github.com/Sodelin/Research-Commons/blob/1362d274753a417e85cf88b79c3a039ea4530ca0/research/2026-12-09-focused-1330-tomography-and-affine-recursion/README.md) bounds atom energy under its stated smoothing, overlap and frequency hypotheses. All choices of union from that single partition share the inequality even if selected after the residue, with no exponential multiplicity cost.
3. **C.** A real obstruction: with T observed primes and largest atom mass Vmax, the populated atoms have mass at most T Vmax. When this is below 1, their complement is an empty union with corresponding discrepancy. This cannot be fixed by an analytic estimate.

## P2: two-per-pair carry growth for every fixed even parameter
4. **A.** For a=2 use the [affine certificate](https://github.com/Sodelin/Research-Commons/blob/1362d274753a417e85cf88b79c3a039ea4530ca0/research/2026-12-09-focused-1330-tomography-and-affine-recursion/README.md). For a=4 the generic 20-state graph has 18 nonzero states. In the one-pair vector initialized at one on nonzero states, six entries are 3 in the d-bit phase or 4 in the e-bit phase; the other entries vanish. The exact next-step vector doubles componentwise, so homogeneity proves all depths.
5. **B.** For even a≥6 the persistent large-a live carry states alternate (−2,1)↔(2,−1), with digit pairs (a−1,0),(a,1) and (0,a−1),(1,a) respectively. Both choices enter the same tagged state and have opposite first-row parity. Over two edges each bit value has two options for either functional d or ηd+e; bounded entry and exit cost only an a-dependent constant.
6. **C.** This gives O_a(2^j) sliced paths and the exponent log₂(β²/4) in the local integer-model density for every fixed even a≥2, uniformly in prefix depth. No uniform-in-a constant, sharpness, prime distribution, or Lean check.

## P3: compute the first hit with iterated-logarithmic search
7. **A.** A cyclic shift r of a j-digit low word changes its signed sum by at most (B−1)min(j,ceil(log_B(|r|+1)))+B. Split off those low digits: the high word changes by at most one cyclic carry.
8. **B.** For the crossing z* of e(z)=t+Qz−S_j(a(z)), F(z)=ceil((S_j(a(z))−t)/Q) has F(z*)∈{z*,z*−1}. A point at radius R goes to a radius at most 1+ceil(((B−1)ceil(log_B(R+1))+B)/Q). Start at zero with radius 2+ceil(j(B−1)/Q), iterate down to a bounded radius, then scan. Since Q≥B², this requires O(log*(j+2)) signed-word evaluations.
9. **C.** Keep the four outputs as compact geometric runs if their expanded words are huge. The special all-maximal coset uses quotient arithmetic as before. 126 exact long-word controls corroborated the crossing bounds, not a Lean proof or a measurement of host BigInt complexity.

## Tomography A: real arithmetic improves the finite lower bound
10. **A.** For m in [1,000,000,2,000,000], screen m±1 by primes ≤125. Since 127³>2,000,001, each surviving arm is prime or semiprime. A modular mark by p>125 at the threshold p²≤m±1 establishes one semiprime side; this need not identify any PP center.
11. **B.** Counted N=17634, G₋=6832, G₊=6821, giving bare bound N−G₋−G₊=3981. On either marked side, certify a double-semiprime when the opposite arm hits a divisor 125<r≤U. Count the union of directed certificates, not their sum. For U=200,300,500, the union counts are 1130, 1783, 2349.
12. **C.** Since PP=N−G₋−G₊+SS, the real-arithmetic finite lower bounds are 5111, 5764, 6330 respectively. Independently replayed by segmented modular marking, without testing PP or the primality of unmarked opposite arms. Not uniform at arbitrarily distant scales.

## Tomography B: actual rough arithmetic defeats two moments
13. **A.** The following rows are in (SS,SP,PS,PP) order, common wheel phase 12 mod 30 and cube-root roughness at X=4,500,000 (all prime factors >166).
    - p=733, q=269, (u,v)=(-1,-2): 650172, 628182, 634032, 612042. Product pq·uv=394354.
    - p=587, q=229, (u,v)=(-3,-4): 1293162, 1240332, 1265682, 1212852. Product pq·uv=1613076.
    - p=197, q=1019, (u,v)=(2,5): 3471732, 3483552, 3624582, 3636402. Product pq·uv=2007430.
14. **B.** The first two signed square gaps add to the third, since 394354+1613076=2007430. Reverse the third switch. The resulting populations A={650172, 612042, 1293162, 1212852, 3483552, 3624582} and B={628182, 634032, 1240332, 1265682, 3471732, 3636402} have the same six-row count, phase, separate least-factor ID totals, sum 10876362, and squared sum 29213326182924; PP counts are 2 and 1.
15. **C.** Therefore second moments cannot recover PP on this selectable-population model, even with real cube-root-rough integer rows. This is not a claim about altering the actual primes in a fully specified interval. The single-switch result remains true.

## General connection: modular views recover polynomial abc slack
16. **A.** For F=ABC∈ℤ[x] of degree n≥1 and coefficient bound H, let S be the (2n−1)-square Sylvester matrix of F,F′. At p>n preserving the leading coefficient, deg rad(F mod p)=rank_mod_p S−(n−1); modular reduction cannot increase rank.
17. **B.** Hadamard bounds a nonzero maximal rational-rank minor by (√(2n−1)nH)^(2n−1). If the product of distinct eligible primes exceeds that number, at least one preserves that minor, so the maximum observed rank is the rational rank. This gives an exact finite replay for radical degree (and polynomial abc slack for coprime A+B=C) without factoring F.
18. **C.** At a single p≥5, A=x²+p,B=1,C=x²+p+1 preserve degrees and pairwise coprimality while the radical degree drops 4→3. This complements the [already formalized Mason–Stothers theorem](https://leanprover-community.github.io/mathlib4_docs/Mathlib/NumberTheory/FLT/MasonStothers.html); it supplies no integer abc proof.

19. **Overview.** Arithmetic caps genuinely improve a finite bound. Adding a second moment does not eliminate ambiguity. These are different questions and both tests mattered.
20. **Next.** Pursue scale-sensitive estimates for independently certified opposite-arm divisibility, rather than assuming finite gains persist. For measurement design, search for combinations of real switches before adopting a moment as globally informative.

## Factor witness
Pairs give the two factor products; 1 marks a prime arm. Nonunit factors independently checked.
- 650172: 733·887 and 269·2417.
- 628182: 733·857 and 628183·1.
- 634032: 634031·1 and 269·2357.
- 612042: 612041·1 and 612043·1.
- 1293162: 587·2203 and 229·5647.
- 1240332: 587·2113 and 1240333·1.
- 1265682: 1265681·1 and 229·5527.
- 1212852: 1212851·1 and 1212853·1.
- 3471732: 197·17623 and 1019·3407.
- 3483552: 197·17683 and 3483553·1.
- 3624582: 3624581·1 and 1019·3557.
- 3636402: 3636401·1 and 3636403·1.
