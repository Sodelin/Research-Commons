# Prime terminal-block frequencies in every fixed radix B for the reducible (B,−1) family

December 9, 2026. Scoped hand proof with independent AI audit and exact finite controls, produced in ChatGPT under the Research Commons steward’s direction. This extends the [published binary solution to Chang–Verwee Problem 3](https://github.com/Sodelin/Research-Commons/blob/26d384c1cd099277c0fa56e69ea057ac0f852653/research/2026-12-09-chang-verwee-problem3/README.md) and its [integer-only arbitrary-radix precursor](https://github.com/Sodelin/Research-Commons/blob/463408de6ac33635dfedb03c6be8a661badea28a/research/2026-12-09-chang-verwee-problem3-radix-transport/README.md). It is not an arbitrary Pisot, growing-radix, or shrinking-window theorem. No Lean certificate, external referee, VibeMathed submission, or priority claim.

## Theorem and sector identity

Fix any integer B≥2, including composite B, with companion recurrence weights \(H_i=(B^i-(-1)^i)/(B+1)\). The high-first complete blocks are the singletons \(0,\ldots,B-2\), and pairs \((B-1,a)\) with \(0≤a<B\). For every fixed complete low ending W of digit length m, and any fixed reduced prime progression \(p≡r_0\pmod q\), the relative frequency of W among its primes is \(B^{-m}\). In particular the B−1 singleton terminal types each have frequency 1/B, and the B two-digit types each have frequency 1/B². No claim of uniformity in those fixed parameters.

Write \(A=B+1,Q=B²\). The precursor proves canonical uniqueness by adjacent intervals at the top block. If C is the weight-value of W and u is the ordinary base-B code of its high tail, legality of that tail is equivalent to \(v=v_B(u+1)\) even, where v_B means divisibility by *full* powers of B. Set \(t=(-1)^{m+1}S_B(u)\) for the alternating base-B digit sum; \(x=Ap+t-AC=B^{m+1}u\). For each even v and each \(j\in\{1,\ldots,B-1\}\), the exact sector is
```
M=B^(m+v+2),   x≡B^(m+1)(jB^v−1) (mod M),   S_B(x)=t,   x≥0.
```
The congruence itself supplies the necessary divisibility and the exact full-B valuation. These sectors are disjoint by canonical uniqueness. For p≤X fix L=floor(log_Q X), trim v≥V=C₁ log L and |t|>T=sqrt(C₂ L log L) (use suitable constants depending on the fixed parameters). The first discards O(X B^−V+1) possible integer tails. The second discards O(X L^−K) for as large a fixed K as needed by independent bounded radix-Q digits in a containing full integer box and Hoeffding. Both are o(π(X;q,r₀)) for the fixed progression. There are O_B(sqrt(L log L) log L) retained sectors. For each, ignore O_{B,W}(1+T) early p for which x could be negative; even summing these is negligible. This trimming is on possible integer tails and uses no prime claim.

## Conditional prime local law for S_B(Ap+b)

On a positive integer of radix Q, the single-digit weight is \(w(a+Bb)=a-b\). Its mean is 0 and variance \(σ²=(B²-1)/6\). In this section b is an arbitrary retained shift \(t-AC\). For each reduced class of a modulus bounded by a fixed power of log X, the local probability at t for the conditional prime distribution is
```
(B+1) g_L(t) + O(L^(ν−1) log L),   t≡b (mod B+1),
g_L(t)=exp(−t²/(2σ²L))/sqrt(2πσ²L),
```
uniformly in the retained shifts and targets; otherwise it is zero after discarding the early nonpositive inputs. Fix 0<κ<ν<1/2.

**Minor arcs.** For negative integers extend by \(S_Z(-z)=-S_B(z-1)\) for z>0. The reflection \(w(Q-1-d)=-w(d)\) gives the exact split \(S_Z(Q^jH+r)=S_Z(H)+S_B(r)\) for all integer H and 0≤r<Q^j. Apply [Mauduit–Rivat, Definitions 1–2 and Theorem 1](https://ems.press/content/serial-article-files/32075#page=3) to \(e(αS_Z(An+b))\), with \(e(x)=\exp(2πix)\).

For the carry hypothesis, split input n into its block index ℓ and its bottom k digits. After reducing ℓ mod Q^ρ, exclude the final wrap class. At the remaining indices, the affine high part changes under the allowed small input increments only in a terminal band of width <2A Q^k; since A is a unit modulo Q^ρ, at most 2A+1 classes of ℓ can land there. For all others the high parts cancel in both the full and the truncated difference. This is a fixed bound independent of b and α. For the Fourier hypothesis, in f(u Q^k) strip the bottom k digits of b by the signed split, leaving an affine slope A in u. On a complete range u<Q^λ it spans at most A+1 constant-high intervals. Complete each interval (including any real frequency) to the grid with O_B(1+λ) discrete Fourier norm, and permute by the affine unit A. The full-digit factor is \(D_B(α-θ)D_B(-α-Bθ)\), \(D_B(y)=B^{-1}\sum_{a<B}e(ay)\); the adjacent pair in the squared modulus gives \(|D_B(y)|≤\exp(-8\|y\|²/B²)\). Set δ=\(\|Aα\|\). Because \(B(α-θ)-(-α-Bθ)=Aα\), at least one distance is ≥δ/A. Thus the loss per radix-Q digit is at least \(\exp(-c_Bδ²)\) in modulus. Absorb the completion by the nondecreasing exponent \(γ(λ)=\max(0,c'_Bδ²λ-C_B\log(2/δ))\) for suitably chosen constants if δ>0. The theorem, additive projection to a progression, removal of higher prime powers and partial summation give arbitrary fixed logarithmic saving outside A arcs of radius \(R=C\sqrt{\log L/L}\) centered at multiples of 1/A, by fixing C sufficiently large. Normalizing with Siegel–Walfisz costs at most a fixed log power. The mechanism and constants are for each fixed B.

**Middle digit moments.** A specified digit at place j is an interval indicator of length Q^j on the cyclic group of size Q^(j+1). A nonzero mode u survives exactly when Q does not divide u. Its reduced denominator then does not divide Q^j: Q^(j+1)|uQ^j would be equivalent to Q|u. Thus the highest active place in a product contributes a prime divisor of B whose denominator exponent is strictly larger than all earlier ones. This is the crucial point for composite B, where numerical denominator sizes need not be totally ordered. The affine unit A preserves that exponent and a polylogarithmic AP twist cannot cancel it at middle j. For \(L^ν≤j≤L-L^ν\), reduced denominators are between \(Q^{c_B L^ν}\) and \(XQ^{-c_B L^ν}\) for a sufficiently small c_B>0: the first follows from the large retained prime exponent, the second from the top grid and only a polylogarithmic extra denominator. Apply [Drmota–Mauduit–Rivat, Lemma 4.3](https://www.dmg.tuwien.ac.at/drmota/DMRcomp.pdf#page=12) to each nonzero term over the ordinary primes, and use Siegel–Walfisz for normalization. The zero term has the product probabilities. The Fourier ℓ1 cost O_B(1+j) per digit comes from the geometric sum. Hence for d≤L^κ distinct middle positions the joint distribution differs from independent uniform digits by at most \((C_BL)^d\exp(-c_BL^ν)\). The affine shift b only adds unit phases. This step does not import the source's final local limit for ordinary digit sums.

**Major arcs and errors.** Expand moments of the normalized middle-digit sum up to an even D≍L^κ; group repeated positions before using the cylinder bound. Errors are \(\exp(-cL^ν+O(D\log L))\). The independent even absolute moment is ≤(C_B sqrt D)^D (by the bounded-digit tail bound), so the truncated Fourier series has a negligible Taylor remainder for |β|≤R, specifically \((C_B\sqrt{\log L/D})^D\). The iid characteristic function is \(|D_B(β)|^{2J}\), J=L+O(L^ν), yielding \(\exp(-2π²σ²Lβ²)\) with additive error \(O_B(Lβ^4+L^νβ²)\). Deleting the O(L^ν) end digits costs O_B(L^ν|β|) pointwise irrespective of independence. The signed sum on positive inputs satisfies \(S_B(x)≡x\pmod A\), so moving to another arc contributes the exact lattice phase; here x=Ap+b. The arc integrals produce the factor A at the allowable t. The dominant integrated error is O(L^ν R²)=O(L^(ν−1)log L); the other integrals are smaller. Summing over the retained sectors gives o(1) because ν<1/2. Early negative inputs were discarded before using the lattice, not assumed to satisfy the same congruence.

## Sum the sectors without treating prime units as all residues

For fixed q put \(Q'=\operatorname{lcm}(q,M)\), \(ρ=φ(q)/φ(Q')\). Since A is a unit modulo M, t mod M and the resulting prime class mod M correspond bijectively. Among t residues exactly \(1/ρ\) are compatible with the fixed reduced class and produce a unit mod Q': they are the fiber of that class under the surjective unit reduction map. Consequently the density of compatible t is \(1/(Mρ)\), not \(1/M\) by itself. These conditions are periodic modulo \(\operatorname{lcm}(\gcd(q,M),\operatorname{rad}(B))\), bounded for fixed q and B. The Gaussian mass on them is that density plus O_{B,q}(L^−1/2) by total variation; tails are negligible by choosing T large. Each compatible prime class has relative weight ρ by Siegel–Walfisz. The local mass therefore contributes \((B+1)/M\) per fixed (v,j), with total o(1) error after summing including rounding, local, and tail errors. Finally sum over all B−1 labels and even v:
```
(B+1)(B−1) B^(−m−2) Σ_{v≥0 even} B^(−v) = B^(−m).
```
This also proves that any fixed finite residue classifier for the block types is no better asymptotically than always guessing a most common singleton in each reduced progression. It neither proves primes for arbitrary irreducible recurrences nor a law after q,m, or B grow with X.

## Exact finite control for the top-denominator lemma

The following checks selected nonzero modes in prime and composite radices; it does not replace the hand proof or analytic estimates.
```js
function gcd(a,b){return b?gcd(b,a%b):a;}let checks=0;for(const B of [3,4,6,10,12]){const q=B*B;
for(let j=1;j<=3;j++){const Q=q**(j+1),n=q**j;
for(let u=1;u<Math.min(Q,5000);u++)if(u%q){const den=Q/gcd(Q,u);if(n%den===0)throw Error("top divides lower grid");checks++;}}}
return checks;
```

## Quantitative follow-on

The [separate growing-word and critical-profile note](https://github.com/Sodelin/Research-Commons/blob/6446cd775179afc8adc160b36d07ceab9ccc04be/research/2026-12-09-chang-verwee-critical-sampling/README.md) establishes precisely where a terminal word whose length grows can retain the fixed-word rate, and where the progression-dependent rate differs. This original proof remains scoped to fixed words and progressions.
