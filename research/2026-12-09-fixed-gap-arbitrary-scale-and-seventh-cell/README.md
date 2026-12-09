# Fixed gaps at arbitrary scale: six lanes and a seventh cell audit

December 9, 2026. Nolan asked for independent attacks on the actual structural limits, not six versions of one restricted count. Elementary hand arguments, named imported sieve estimates, and an independently checkable finite computation. No Lean receipt or twin-prime infinitude claim.

## 1. Arbitrary ordered first failures
1. **A.** Fix H, B≥2H+2, W=product of the primes up to B, and one surviving midpoint class r mod W. Consider H consecutive eligible positions in that class, m_i=m_0+iW. Give them any ordered list of distinct primes p_i>HW+2 and left/right sides s_i.
2. **B.** For p_i impose m_0≡−iW−s_i. The other positions/sides differ by nonzero amounts smaller than p_i (including opposite side difference 2). For each unassigned prime B<q<=max p_i avoid the at most 2H values −jW±1, which is possible. Combine with r by CRT and take m_0 above all entrances. Then each marked prime is the exact first failure, in the desired order and side.
3. **C.** This is a constructive realization for every finite H, not uniform suppression of failures. A finite wheel does not constrain the next failure order into a simpler monotone sequence. In general, assigned collisions and local forbidden-class exhaustion are exactly the compatibility checks at the finitely many relevant primes.

## 2. Both semiprime factor coordinates at once
4. **A.** With q_−,q_+ the prime cofactors of smaller prime factors a,c, the gap forces c q_+−a q_−=2, hence q_−=b_0+c t, q_+=d_0+a t. The admissible t range has length at most X/(ac)+1 in a physical interval of scale X; order and positivity only shrink it.
5. **B.** If ac<=X^(1−δ) with fixed δ>0, sieve the two cofactors in t up to a small fixed power of X/(ac), below a,c. At odd small primes the two roots are distinct because their simultaneous occurrence implies the prime divides 2. The two-dimensional Selberg upper bound gives O(X/[ac log²(X/(ac))]) per fiber. For exponent bands U,V for log a/log X and log c/log X with U+V<=1−δ, summing prime reciprocal masses gives O_δ(X/log²X·(|U|+1/log X)(|V|+1/log X)).
6. **C.** The corner ac>X^(1−δ) forces each smaller factor to be in the top width-δ band at the square-root endpoint; the one-arm two-form upper sieve gives O((δ+1/log X)X/log²X) there. The two-band gain is useful away from it, but this is not a log saving for the full bulk or a proof that its constant beats a lower bound for PP.

## 3. What marginal data determines
7. **A.** A signed score is determined by all one- and two-slot marginals exactly when it lies in the span of one- and two-slot functions on the allowed support. This is the row-space/kernel criterion; rational witnesses can be scaled to literal integer tables. On a full product equivalently every mixed discrete difference in three distinct coordinates vanishes; expansion around a basepoint gives the pairwise decomposition.
8. **B.** When no such decomposition exists, any pointwise pairwise potential below the score supplies a valid lower estimate from the marginals. The optimal such potential is sharp for the finite relaxed problem with real masses by LP duality. Do not assume arbitrary multi-marginal integer integrality. For binary k with all (k−1)-marginals, only the alternating-parity perturbation remains, and nonnegative integer bounds on that one parameter give exact integer score extrema.
9. **C.** Example: for k≥4 fair pairwise-independent bits, the sharp range for all bits equal is [0,1/k] if k even, [0,1/(k+1)] if k odd. From the marginals E[(S−k/2)^2]=k/4, where S counts ones. Extreme values of S give the event; all other S cost squared distance at least 0 or 1/4. Equality concentrates remaining mass on the central weight(s); zero is attained by mixing central weights with weights 1,k−1. Symmetric mixtures yield fair pairwise independence. These are abstract exact table controls, not arithmetic distributions.

## 4. Unconditional neighboring existence theorems
10. **A.** [Goldston–Graham–Pintz–Yıldırım, Thm 3](https://arxiv.org/pdf/math/0609615#page=4) proves infinitely many outputs in which both components of an admissible pair are P₂, with factors >n^(1/10). Hence prescribed gap 2, and any fixed nonzero even gap (up to order), for **at most** two prime factors on each side.
11. **B.** Their Thm 2 on offsets (0,2,6) gives a fixed gap among 2,4,6 with arbitrarily large pairs of products of exactly two distinct primes, with factor lower bound n^(1/144). [Published paper](https://doi.org/10.1112/plms/pdn046); the [corrigendum](https://doi.org/10.1112/plms/pds053) describes its correction as to the proof of Thm 1.
12. **C.** Either theorem is a genuinely unbounded joint result; neither picks both colors prime at gap two nor estimates the cube-root-rough sign. Exact gap, depth of cutoff, and exact colors are independent requirements here.

## 5. First-hit obstruction in every radix
13. **A.** Fix radix B≥2, a legal Jacobsthal-family complete ending W of m digits and value C, and 1≤h≤m+1. Let M=B^h, T=floor(M/2), b=B−1, K=ceil(T/b). Choose r so (B+1)(r−C)≡(-1)^m T mod M. By the [exact radix transport](https://github.com/Sodelin/Research-Commons/blob/463408de6ac33635dfedb03c6be8a661badea28a/research/2026-12-09-chang-verwee-problem3-radix-transport/README.md) a tail u must have alternating digit sum S_B(u)≡T, and legality is v_B(u+1) even.
14. **B.** Below length 2K−1, neither positive T nor negative −(M−T) fits. If b∤T, at length 2K−1 put K−1 maximum digits in the higher even-index slots, remainder T−b(K−1) at index zero, and zeros in odd slots. This is legal. If b|T, the positive extremizer at lengths 2K−1 or 2K ends with exactly one maximum digit and is illegal. For B=2, use K maximum digits on odd slots at length 2K to obtain −T. For odd B and even h, M−T=T+1 does not fit at 2K; at 2K+1 put K maximum digits in higher even slots and zero at index zero.
15. **C.** Minimum length is 2K for B=2, 2K−1 for even B≥4 or odd B with odd h, and 2K+1 for odd B with even h. Literal tests checked ten base/length cases. Thus an exact threshold exponential in the modulus for the represented first hit; no claim that it is prime or that h>m+1 has this same rule.

## 6. An arithmetic family that passes indefinitely deeper screens but is never twin
16. **A.** Put m−1=(t+3)(6t+5) and m+1=(t+1)(6t+17) for t≥2. Expanding gives difference 2; both are always composite. The four linear factors are admissible: use t even at 2 and t≡1 mod3; for p≥5 at most four residues fail.
17. **B.** CRT picks t in [W,2W) for each cutoff y with W the product of primes <=y, so both composite arms pass even a cutoff of logarithmic order in m along escaping t. A standard dimension-four lower-bound sieve also gives a fixed positive power, far below cube-root: mod squarefree d the relevant [T,2T] count is Tν(d)/d+O(ν(d)), ν(d)≤4^ω(d)≤τ₄(d), ν(p)=4 off finitely many primes. Distribution level D=T^(1/2) gives aggregate O(D log^O(1)T) even after fixed divisor weights. Choose z=T^(1/(2s)) with fixed s safely above the sieve threshold. The positive lower-sieve main term has order T/log⁴T and dominates the remainder. See [multidimensional lower-sieve formulation, Maynard §4](https://arxiv.org/pdf/1205.5021).
18. **C.** At the true cube-root cutoff y=floor((m+1)^(1/3)), each linear factor is >y but <(y+1)^2 for large t. Thus this same family passes that cutoff exactly when all four linears are prime. That simultaneous-primality claim is unproved here; passing even some polynomially growing screens is demonstrably not the same as being twin.

## Seventh: fixed cell, actually bounded

Before inspecting counts fix n≡11 mod 30, n in [500000,1000000], with both n and n+2 free of factors <=100. Here each arm has at most two factors; two semicompound arms are precisely two semiprimes. Enumerate their ordered smaller-prime factors p,r, p,r>=101, impose p<=q and r<=s, and solve r s−p q=2. The required starting phase imposes a single extra t congruence mod30 because gcd(pr,30)=1. Apply a certified upper screen: both cofactors avoid prime divisors <=w. Each actual semiprime pair survives each of the screens. Maximum possible cofactor is floor(1000002/101)<9901, so crossing all candidate cofactors through 97 is exact (every composite has a prime factor <100, and 97 is the largest such prime).

| Cofactor sieve w | Count / upper bound |
|---:|---:|
| none | 2276 |
| 7 | 1643 |
| 19 | 887 |
| 47 | 560 |
| 97 | 492, exact |

Independent least-prime-factor enumeration retrieved the same 492 individual starts and full (PP,PS,SP,SS)=(1199,754,789,492). Finite PP−SS=707; neither this margin nor the screen's practical tightness is asserted at all scales. To reproduce: for every p,r in primes [101,1000], p≠r, take q0 the least residue solving p q0≡−2 mod r, s0=(p q0+2)/r, and enumerate q=q0+r t, s=s0+p t subject to p q in the stated interval and cell, q>=p, s>=r. Test the two cofactors against each of the five indicated thresholds.

19. **Overview.** We now have an exact finite query for any size, infinite families that satisfy substantially weaker queries, and a two-factor window saving on the actual hard set. None supplies an unbounded interval-by-interval positive margin for the exact gap-two prime pair question.
20. **Next.** Attack the interior two-factor constant and near-square corner separately, demand a genuine lower margin uniform at arbitrarily large scales, and keep the phase-specific finite check as a validation fixture rather than using it to pick an asymptotically favorable cell after the fact.
