# Two exact refinements: a P6 density and an auxiliary-prime palindrome exclusion

Dec. 9, 2026. Bounded paper-proof results with separate exact controls, not new Lean replays or priority claims.

## Sobolewski P6 at the fixed pattern 110

By the [pinned anchored P6 criterion](https://github.com/Sodelin/Research-Commons/blob/cc837c80a0379bf1b4de0ff235de1812ea82d44f/research/2026-12-07-sobolewski-p6-anchored-doubling/README.md) for [Sobolewski §6 Problem 6](https://arxiv.org/html/2204.05287#S6), take prefix 11 and modulus 4. Even d never hits the suffix class 3, so its lengths agree. Steps d≡3 mod4 hit immediately, so they do not agree. For d≡1 mod4 the first hit is at index 3. At indices 1 and 2 the count parity of 110 is the same, as appending zero creates a new occurrence only when d ends 11. The zero input has parity zero. Therefore the accepted steps are exactly all even d together with d≡1 mod4 having an odd overlapping count of 110.

In a binary interval with fixed high prefix and low suffix 01, divide free bits into disjoint 9-bit chunks. In the first chunk equal to either 000000000 or 000110000, exchange those words. The fixed zeros at the edges ensure unchanged cross-boundary matches, and the deletion/insertion changes the internal parity by one. The first eligible chunk stays first, giving an involution. Inputs with no eligible chunk have proportion at most (1−2/512)^floor(K/9) with K free middle bits. This is uniform in the fixed high prefix, so the dyadic decomposition of [1,X] gives a power-saving absolute imbalance for the residue 01. Its conditional odd-parity density is 1/2. The natural accepted-step density is consequently 1/2+1/8=5/8. As an exact finite check at cutoff 2^20, 654,432 steps met the criterion (not equal to the limiting fraction). No claim for all patterns or all-start lengths.

## Excluding exponent 211 even along a 211-adic survivor

Write N=[1^h0^z1^k0^z1^h]_2 with h,z,k≥1. The algebraic formula with A=2^h, R=2^z is N=(A−1)(A·2^k·R²+1)+(2^k−1)AR. If A=2,R=−1 modulo an auxiliary prime, N≡3 there for every k.

Take prime ℓ=1,155,859, verified by trial division through its square root. Then ℓ−1=211·5478, with 5478=2·3·11·83. The order of 2 modulo ℓ is 5478: the exact residues at exponents 5478/q for q=2,3,11,83 are 1155858,720782,117041,729591 and 2^5478≡1. Also 3^5478≡111721≠1, excluding 211th powers mod ℓ.

For instance h≡1,z≡9555 mod44310 is a width lift for which the old p=211 local test permits k≡145 mod210. Refine to h≡1 and z≡28,855,365 mod40,455,030. This retains the old width lift and ensures z≡2739 mod5478, so A=2,R=−1 mod ℓ. Thus those palindromes are not 211th powers despite the earlier local test allowing that k class. This displays why adding an independent prime can do what merely raising the old modulus cannot. The order and CRT reductions were directly checked. In fact every old width lift is compatible with the auxiliary widths because gcd(44310,5478)=6 and the old widths are h≡1,z≡3 mod6. No assertion covers all widths or all perfect-power exponents.
