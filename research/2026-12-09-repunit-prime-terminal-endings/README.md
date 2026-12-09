# Prime terminal endings in the greedy repunit system with roots B and +1

December 9, 2026. Hand proof and independent AI audit in ChatGPT under the Research Commons steward’s direction. Exact finite arithmetic replay below; no Lean verification, priority statement, external referee or VibeMathed submission. This is a different reducible recurrence from [Chang–Verwee Problem 3 and its B,−1 extension](https://github.com/Sodelin/Research-Commons/blob/c2f312cd375f0c4c13480ff41e50648bd5c5e98c/research/2026-12-09-chang-verwee-all-radix-prime-laws/README.md), and not the irreducible Pisot growing-window problem. It follows up the candidate separated in the [second six-way audit](https://github.com/Sodelin/Research-Commons/blob/7da592c29e8b43eaeecbb8b9dc868c03721b83a2/research/2026-12-09-chang-verwee-cubic-six-way/README.md).

**Theorem.** Fix an integer B≥2, weights \(H_i=(B^i-1)/(B-1)\) for i≥1, and a legal lowest word of m greedy digits in these weights. Among primes, also relative to any fixed reduced arithmetic progression, its limiting frequency is \((B-1)/B^{m+1}\) if the word is nonzero, and \(B^{-m}\) if it is \(0^m\). We make no uniformity claim in growing m, q, or B.

## 1. Exact greedy parser and prime sectors

Put A=B−1, let s_B be the usual unsigned digit sum, and \(F(x)=(Bx-s_B(x))/(B-1)\). This is the value of the ordinary base-B digits of x read as digits in the H_i weights. Incrementing x gives \(F(x+1)-F(x)=1+k\), where k is the length of its trailing run of B−1 digits. Thus every n has exactly one form F(x)+j with 0≤j≤k. If j=0 use the ordinary digits of x. If j>0 replace the lowest j digits by zero except for a digit B at position j. This adds exactly j by \(BH_j-(B-1)\sum_{i=1}^j H_i=j\). These words are greedy: below any higher position the lower ordinary digits sum to less than its weight, and if one B is present the lower part at that position is exactly one less than the next weight \(H_{j+1}=BH_j+1\), with all still lower digits zero. Conversely the consecutive F(x) intervals exhaust the integers, so the described grammar is exact.

For a fixed nonzero legal ending of m digits, one insertion index j is determined (j=0 if there is no B), and x must lie in one definite class D modulo B^m. The all-zero ending has j=0, x≡0 mod B^m, or one sector for each j>m with x≡−1 mod B^j. Write h=m or j as appropriate, M=B^(h+1), t=s_B(x). The prime condition exactly reduces to
\[
Ap+t-Aj\equiv BD\pmod M,\qquad
s_B(Ap+t-Aj)=t,
\]
on the retained range with nonnegative affine input. The argument equals Bx, and appending a zero leaves this unsigned digit sum unchanged, so there is **no division by B in the analytic observable**.

## 2. Exact analytic input and uniform error

Take L=floor(log_B(AX)), μ=(B−1)/2, σ²=(B²−1)/12. Discard j>J with J a sufficiently large fixed multiple of log_B L: since x≤p and x≡−1 mod B^j there, the count over all integers is O(X B^−J+log X). Discard |t−μL|>T for T=√(K L log L) with K large. Independent bounded ordinary digits in a containing full box show the integer count is O_B(X L^−D) for arbitrarily large fixed D by increasing K; at worst multiply by O(log X) possible insertion indices. Both errors are o of the prime count in any fixed reduced progression. For retained t,j the shift b=t−Aj is eventually nonnegative and O_B(L), so neither an unproved negative-digit extension nor division through a congruence is needed. Moduli for retained sectors are polylogarithmic.

**Minor arcs.** Apply [Mauduit–Rivat, Definitions 1–2 and Theorem 1](https://ems.press/content/serial-article-files/32075#page=3) to \(f(n)=e(αs_B(An+b))\), with e(x)=exp(2πix). The carry check reduces the input block index mod B^ρ; discard the one wrap class and O_B(1) affine terminal boundary classes, since an allowed increment has size at most 2A B^κ and A is a unit mod B. Else the high parts cancel exactly in both differences. For the Fourier check strip the bottom κ digits of b in f(uB^κ); the remaining Au+b′ ranges over at most A+1 constant-high intervals on a complete input block. First complete the real-frequency weights on each interval to the finite grid (logarithmic ℓ1 cost); then the affine unit permutes the residues. On that grid adjacent factor phases \(x_i=α-B^iθ\) satisfy \(Bx_i-x_{i+1}=(B−1)α\); one in each disjoint pair has distance ≫_B δ from an integer for \(δ=\|(B−1)α\|\). Each nontrivial digit mean contracts by a quadratic exponent in that distance. A nondecreasing exponent \(\max(0,c_Bλδ²-C_B\log(2/δ))\) absorbs the grid completion. With δ≥L^(-1/2+η), any fixed logarithmic saving follows for fixed η>0. Additive AP projection, prime power removal and partial summation transfer the Λ estimate to conditional primes; Siegel–Walfisz costs only fixed log powers.

**Middle-digit moments.** At position i the digit event is an interval indicator modulo B^(i+1). A nonzero Fourier numerator survives only if it is not divisible by B, so some prime dividing B gives its reduced denominator a higher exponent than all lower places. Multiplication by A is a unit there. The polylogarithmic AP twist cannot cancel this leading prime exponent in the middle places; adding it costs at most another polylogarithmic factor on the upper denominator. For positions L^ν≤i≤L−L^ν, reduced denominators are between B^(c_B L^ν) and X B^(−c_B L^ν), with c_B>0 sufficiently small. Use [Drmota–Mauduit–Rivat, Lemma 4.3](https://www.dmg.tuwien.ac.at/drmota/DMRcomp.pdf#page=12) for the ordinary prime exponential sums; the shift contributes phases only. Fourier ℓ1 cost per digit is O_B(L) by the finite geometric sum. So joint distributions at d≤L^κ distinct middle positions differ from independent uniform digits by at most (C_B L)^d exp(−c_B L^ν).

**Local law.** Choose 0<2η<κ<ν<1/2−2η. Expand normalized centered moments up to an even D≈L^κ, reducing repeated positions first. The moment error is exp(−cL^ν+O(D log L)); the D-th absolute moment is at most (C_B√D)^D by Hoeffding and comparison. Taylor remainder on |θ|≤L^(-1/2+η) is therefore at most (C_B L^η/√D)^D. The independent digit distribution is symmetric around μ; its centered characteristic function gives the Gaussian with integrated fourth-order error O(L^−3/2), plus a smaller correction for the number of omitted positions. Adding back O(L^ν) end digits gives pointwise error O_B(L^ν|θ|), hence integrated error O_B(L^(ν−1+2η)), with the minor arcs negligible. Positive affine inputs obey s_B(n)≡n mod A, so the A equally spaced arcs add the exact lattice factor A at t≡b mod A. Thus the conditional probability at each retained t is
\[
A\,\frac{e^{-(t-μL)^2/(2σ²L)}}{\sqrt{2πσ²L}}+O_B(L^{ν-1+2η}).
\]
All bounds used here are uniform in the retained shifts and reduced polylogarithmic residue classes.

## 3. Sum the sectors under a fixed outer prime progression

Fix p≡r mod q, (r,q)=1. For one sector M, t modulo M is in bijection with p modulo M since A is a unit. Compatibility and reducedness leave exactly \(φ(\operatorname{lcm}(q,M))/φ(q)\) allowed t classes modulo M, by surjective reduction of units. The allowable targets can already be tested modulo \(\operatorname{lcm}(\gcd(q,M),\operatorname{rad}(B))\), bounded for fixed q,B. Their Gaussian mass is the density of those targets plus O_{B,q}(L^−1/2), uniformly over phase by total variation. Each compatible prime class has relative mass \(φ(q)/φ(\operatorname{lcm}(q,M))\), by Siegel–Walfisz. The factors cancel to give A/M per sector. The summed local error over O(√(L log L) log L) targets is o(1) by ν+2η<1/2, and Gaussian quadrature and discarded tails are also o(1).

For a nonzero word the one sector gives A/B^(m+1). For the zero word add the exact geometric tail:
\[
\frac{B-1}{B^{m+1}}+\sum_{j>m}\frac{B-1}{B^{j+1}}=B^{-m}.
\]
Unlike the earlier B,−1 family, the value j indexing the possible insertion creates a genuine extra population for the all-zero word.

## 4. Independent exact arithmetic replay

This checks that the explicitly predicted digit vectors match direct greedy digits for 80,183 pairs (x,j). It does not test or replace the analytic asymptotic.

```js
let checks=0;for(let B=2;B<=24;B++){const H=[0,1];while(H.at(-1)<=10000)H.push(B*H.at(-1)+1);
function greedy(n){const d=[];for(let i=H.length-1;i>=1;i--){d[i-1]=Math.floor(n/H[i]);n%=H[i];}while(d.length&&!d.at(-1))d.pop();return d;}
function base(x){const d=[];for(;x;x=Math.floor(x/B))d.push(x%B);return d;}
for(let x=0;x<=3000;x++){const D=base(x),t=D.reduce((p,q)=>p+q,0),F=(B*x-t)/(B-1);let k=0,z=x+1;while(z%B===0){z/=B;k++;}for(let j=0;j<=k;j++){const d=D.slice();if(j)for(let i=0;i<j;i++)d[i]=i===j-1?B:0;if(d.join()!==greedy(F+j).join())throw Error([B,x,j]);checks++;}}}
if(checks!==80183)throw Error(checks);return checks;
```
