# Chang–Verwee: six-way audit, an explicit quadratic Problem 1 range, and exact limits

December 9, 2026. Six independent AI research passes and a separate root proof/check in ChatGPT under the Research Commons steward’s direction. This is a public audit and a collection of scoped results, not an external referee report, Lean certificate, or assertion of priority. Primary statement: [Chang–Verwee v2 §§9.1–9.3](https://arxiv.org/html/2610.10026v2#S9). Terminal words always mean **complete canonical blocks**, not arbitrary equal-width digit chunks.

## Method name and reuse check

Call the recurring pattern **coding–sampling transfer** in this project. This is a descriptive name, not a claim of inventing the method. It is the project’s shorthand for the auxiliary-space and sampling principle developed by [Chang–Verwee, §§6.5 and 9.1](https://arxiv.org/html/2610.10026v2#S6.SS5), together with the quantitative checks needed in individual applications. In the quadratic case the more precise name is **cylinder-to-interval transfer**. A cylinder is simply the set of integers having a specified ending.

1. **Code exactly.** Identify the target with a region in the new coordinates and say what information the change keeps. Retain shared residues, carry states, and any relation between joint coordinates.
2. **Count the right sample.** Supply its distribution or discrepancy in those coordinates. Integers, primes, and squares need not give the same measure. A primed version does not follow from the unweighted version.
3. **Check the boundary and the scale.** Prove that boundaries do not affect the count, or bound that error. For a shrinking target, the absolute counting error must be small compared with that target’s own expected count, uniformly in the range claimed.

[Problem 1](https://arxiv.org/html/2610.10026v2#S9.SS2) is the clearest explicitly posed test: it asks for a growing range, not for this named method. The quadratic slice earns the transfer because its cylinder becomes one interval and a known uniform prime estimate is strong enough. Higher-degree windows generally need their own quantitative boundary argument. The same checklist explains why P2 squares and joint systems can give different results, and why the P3 signed-digit route is an analytic counterpart rather than another instance of exact interval detection. Keep it as a named proof pattern; a standalone theorem should state a new reusable hypothesis-and-conclusion package, not simply rename the existing sampling principle.

## 1. What the paper actually asks

| Question | Status in this audit |
|---|---|
| **P1: uniformly growing terminal words in the paper’s irreducible Pisot-unit setting** | The former [reducible growing-word result](https://github.com/Sodelin/Research-Commons/blob/6446cd775179afc8adc160b36d07ceab9ccc04be/research/2026-12-09-chang-verwee-critical-sampling/README.md) did not answer it. Section 2 below gives a genuine **quadratic unit slice** (including Fibonacci): length \(m≤(1/5-ε)\log_β X\). The full higher-degree setting remains unresolved here. A slowly growing, non-effective range follows by diagonalizing any fixed-word result, but does not give useful explicit growth. |
| **P2: fixed nonunit \(g=(2,a)\), every a≥2, including the local factors and representation space** | [Public proof](https://github.com/Sodelin/Research-Commons/blob/7eccbd148a5aba39e28eb6becb0cd5000178c8f1/research/2026-12-09-chang-verwee-problem2/README.md): odd a gives the same fixed-word law as integers; even a retains a 2-adic coordinate and primes live on its odd part. Selected nonunit cubics and an all-degree conditional compact-orbit method are separate public extensions, not a theorem for arbitrary digit-window overlap. |
| **P3: reducible Jacobsthal g=(2,1)** | [Public proof](https://github.com/Sodelin/Research-Commons/blob/26d384c1cd099277c0fa56e69ea057ac0f852653/research/2026-12-09-chang-verwee-problem3/README.md) gives ½,¼,¼ also in each fixed reduced progression; no finite set of dyadic congruence classes classifies more than half of primes asymptotically. This does not prove that every possible argument using Dirichlet or growing congruences is impossible. [All fixed B](https://github.com/Sodelin/Research-Commons/blob/c2f312cd375f0c4c13480ff41e50648bd5c5e98c/research/2026-12-09-chang-verwee-all-radix-prime-laws/README.md) and the [critical residue-dependent profile](https://github.com/Sodelin/Research-Commons/blob/6446cd775179afc8adc160b36d07ceab9ccc04be/research/2026-12-09-chang-verwee-critical-sampling/README.md) extend this family. |

The paper’s unnumbered directions include short intervals, average distribution over progression moduli, higher Möbius correlations, other arithmetic weights, and lacunary sampling. They are distinct obligations. A new sample set must have the appropriate character estimates and must not concentrate on cylinder boundaries. If the original untwisted arithmetic count is open, moving it into a digit window does not solve it. The paper already covers polynomial sampling in its original unit setting; the public nonunit polynomial results extend it by giving an explicit local sampling weight. The authors’ Tribonacci terminal-factor result is not a solution to the separate problem about Tribonacci digit sums.

## 2. Actual P1 advance: all fixed quadratic Pisot units in the companion family

**Claim.** Fix integer a≥1 and β>1 the root of X²−aX−1. For each fixed \(0<ε<1/5\), uniformly over admissible complete terminal words of total digit length \(m≤(1/5-ε)\log_β X\), the prime count is \(β^{-m}\pi(X)(1+o(1))\). This is the quadratic unit slice of [P1](https://arxiv.org/html/2610.10026v2#S9.SS2), not the general Pisot-unit result. Constants may depend on a and ε.

**One interval, exactly.** Put r=1/β so ar+r²=1. The low-first blocks are d for d=0,…,a−1 and the pair (0,a); the stable digit series uses the conjugate α=−r. Its raw window is \(K=[r-1,r]\). Indeed the one-digit maps \(x\mapsto-r(d+x)\) put adjoining intervals end to end from r−1 to \(-r(r-1)\). The two-digit map \(x\mapsto r²(a+x)\) begins at that right endpoint and ends at r. Their images have disjoint interiors and cover K; iteration gives exactly the infinite complete-block coding image. For any fixed complete prefix W, composition gives an interval of length r^m. The stable code of an integer n reduces to nα modulo 1 because the coefficient of β in the original digit polynomial is n. On the length-one interval K the projection mod 1 preserves interval length; any coding ambiguity at a fixed target comes from its two endpoints (a disagreement at an earlier block is already on the endpoint of that earlier image, hence on the endpoint of any descendant containing it). In fact no nonnegative integer orbit hits a complete-cylinder endpoint. Writing α=−r, the raw endpoints of K are −α and −1−α. For a complete word W with weight-value C_W the α-coefficients of its descendant endpoints are C_W−H_(m+1) and C_W−H_m−H_(m+1), respectively. Both are negative since the complete finite representation has 0≤C_W<H_(m+1). By irrationality, equality mod 1 with nα would require n equal to that negative coefficient. Thus interval counting detects the prime word exactly; even a conservative O(1) boundary allowance would not affect the asymptotic. For the Fibonacci case this agrees with the exact interval detection in [Drmota–Müllner–Spiegelhofer, Lemma 4.1](https://arxiv.org/pdf/2109.04068#page=48); the interval partition above handles every fixed a in degree two.

**Uniform prime counting.** The fixed quadratic α is badly approximable: \(\|kα\|≥c_a/k\), for instance by the integer norm of a linear form in α. For each 1≤h≤X^(1/5), Dirichlet with cutoff X^(3/5) gives coprime b,q, \(q≤X^{3/5}\), \(|hα-b/q|≤1/(qX^{3/5})≤q^{-2}\), and the lower bound gives \(q\gg_a X^{3/5}/h\gg_a X^{2/5}\). For prime exponential sums apply the [Vaughan estimate, as stated in the cited primary sieve paper](https://londmathsoc.onlinelibrary.wiley.com/doi/full/10.1112/plms.12520), \(\sum_{p≤y}(\log p)e(hα p)\ll(yq^{-1/2}+y^{4/5}+y^{1/2}q^{1/2})\log^4(2y)\). All terms are O_a(X^(4/5) log⁴ X) for y≤X (if a form needs q≤y, use the trivial bound below q). Partial summation gives the same conservative bound on the unweighted prime sum. Erdős–Turán with H=floor X^(1/5) yields an unnormalized interval discrepancy \(O_a(X^{4/5}\log^5 X)\), uniformly in the interval. Divide this by r^m π(X), which is \(\gg X^{4/5+ε}/\log X\) in the asserted range. This proves the claim. The exponent is sufficient, not optimized or claimed novel. The higher-dimensional frontier is to get a quantitative boundary cover and enough prime discrepancy in the relevant anisotropic sizes, rather than assume every fractal window is one interval.

Exact check of the interval identities, in the basis 1,r with \(r²=1-ar\):
```js
const out=[];for(const a of [1,2,3,5,8]){const add=([u,v],[x,y])=>[u+x,v+y],neg=([u,v])=>[-u,-v],mul=([u,v],[x,y])=>[u*x+v*y,u*y+v*x-a*v*y],eq=(x,y)=>x.join()===y.join();const L=[-1,1],U=[0,1],r=[0,1],r2=mul(r,r);
const ss=Array.from({length:a},(_,d)=>[mul(neg(r),add([d,0],U)),mul(neg(r),add([d,0],L))]).reverse();ss.push([mul(r2,add([a,0],L)),mul(r2,add([a,0],U))]);if(!eq(L,ss[0][0])||!eq(U,ss.at(-1)[1])||ss.slice(1).some(([l],i)=>!eq(l,ss[i][1])))throw Error("partition");out.push([a,ss.length]);}return out;
```

## 3. Prior art: what was already documented

[Adamczewski–Drmota–Konieczny–Müllner, theorem 1.4 and remark 1.5](https://arxiv.org/html/2009.14773) already transfer fixed finite-valued automatic observables between primes and coprimality-conditioned integer densities. In particular the signed digit sum reduced mod a **fixed** m is automatic in radix B², also after a fixed affine map by a finite-state carry machine. Its fixed-modulus affine law is a consequence of existing tools: for g=gcd(m,B+1), its prime frequency of residue s at the affine input ap+c is
\[
(g/m)\frac{\#\{r\bmod g:(r,g)=1,\ ar+c≡s\pmod g\}}{φ(g)}.
\]
To see the distinction, nonresonant digit characters show cancellation on every fixed integer progression by the radix product; resonant characters reduce to the ordinary residue mod g because the alternating sum and the input agree mod B+1. Apply the automatic transfer to the joint finite observable and the prime number theorem in fixed classes. This is not an exact moving digit-sum local law, a growing modulus law, or the Jacobsthal terminal parser. [Mauduit–Rivat](https://ems.press/content/serial-article-files/32075#page=3) and [Drmota–Mauduit–Rivat](https://www.dmg.tuwien.ac.at/drmota/DMRcomp.pdf#page=12) provide the main analytic ingredients actually used; they do not state the assembled variable-sector result verbatim. The bounded search did not find another exact solution to the named P2/P3, which is not evidence of priority.

## 4. One genuinely different recurrence and the exact next gap

For roots B,+1 take \(H_j=(B^j-1)/(B-1)\), and \(F(x)=(Bx-s_B(x))/(B-1)\) with ordinary digit sum. If x has k trailing digits B−1, the successive interval has size \(F(x+1)-F(x)=1+k\). The integer n=F(x)+j, 0≤j≤k, is represented by the ordinary digits of x at j=0; for j≥1 replace its lowest j digits by zeros except for a digit B at place j. The identity \(BH_j-(B-1)\sum_{i≤j}H_i=j\) verifies the value and the greedy bound beneath each weight. This classifies all endings. On [0,H_(L+1)), a fixed nonzero admissible m-ending has B^(L−m) occurrences; the zero ending has B^(L−m)+H_(L−m), because an inserted B above the fixed prefix also contributes to that word. Dividing by H_(L+1) gives frequencies \((B-1)/B^{m+1}\) for nonzero words, and \(B^{-m}\) for 0^m.

For primes, the exact finite sector \(x≡D\pmod{B^h}\) and insertion j gives \((B-1)p+t-(B-1)j≡BD\pmod{B^{h+1}}\) and \(s_B((B-1)p+t-(B-1)j)=t\). The coefficient B−1 is a unit mod B. This points to a uniform unsigned local limit along affine primes. The earlier alternating local law does not itself verify that unsigned affine version, so no prime theorem for this +1 recurrence is claimed here.

## 5. Ways the transfer breaks, and a useful Thue–Morse/Rudin–Shapiro connection

**Same integer, different recurrence systems.** For a=2 and a=4 in P2, the legal low-first words 110 and 100 have positive individual prime frequencies but their conjunction is impossible. They respectively fix n≡3 and n≡1 mod4: β⁴O₂=4O₂ puts higher-digit contributions in the multiple-of-four tail. In distinct quadratic fields the real phases are rationally independent together with 1, so the joint prime orbit gives a *fiber product over the shared 2-adic n*, not two independent modular choices. Its joint cylinder mass is the integral of the product of the two conditional fiber masses over the common odd local coordinate. In the same-field examples a=2,10 even that product may be too large: α₁₀=3α₂+2 gives a graph relation between the real coordinates after the diagonal quotient. Neither counterexample contradicts either marginal theorem.

**Keep the seam, not the whole word.** A sign from additive digit parity multiplies across a split. A sign from counting adjacent 11s multiplies with one extra factor \((-1)^{[\text{last of left}=\text{first of right}=1]}\). In a finite integer Jacobsthal digit experiment (specified weights and legal no-22 grammar), the low word 020 and residues 4 and 20 mod32 each have 67 completions with the next high digit frozen at 0; the additive-sign sums are +3,−3, and the adjacent-11 sums are 31,33. Thus an unweighted count tie cannot be imported as a weighted one. This is a finite control, not a prime or asymptotic theorem. Here the digits, frozen state and graph below are part of the experimental definition, not a new hypothesis about the paper's original binary model.

```js
const H=[1,2,6,16,44,120,328,896,2448], rows=[];
for(let f=0;f<=2;f++){
 const a=[[0,0,0],[0,0,0]];
 function dfs(i,n,T,R,last){
   if(i===9){
     if(last===2&&f===2)return;
     const r=n%32,j=r===4?0:r===20?1:-1;
     if(j<0)return;
     a[j][0]++;a[j][1]+=(-1)**T;a[j][2]+=(-1)**(R+(last===1&&f===1));
     return;
   }
   for(const d of (i<3?[[0,2,0][i]]:[0,1,2])){
      if(last===2&&d===2)continue;
      dfs(i+1,n+H[i]*d,T+d,R+(last===1&&d===1),d);
   }
 }
 dfs(0,0,0,0,-1);rows.push(a);
}
if(JSON.stringify(rows)!=="[[[67,3,31],[67,-3,33]],[[67,3,23],[67,-3,31]],[[49,3,19],[49,-3,19]]]")throw Error(JSON.stringify(rows));
return rows;
```

## 6. What Lean actually changes

Archived Lean 4.33.1 checked the Jacobsthal finite arithmetic and the FirstConflict finite-language layer. A strict source/compiled check exited successfully; a separate full fresh-import replay did not finish, and the false negative control was rejected. No fresh Lean executable was available on the checked environment for this pass. None of those receipts checks the prime exponential sums or proves P1–P3 in Lean.

There is a sharper interface worth formalizing: if m divides ac and ad, it suffices to give an integer certificate \(uc+vd=1\pmod m\). Multiply the certificate by a and reduce mod m to get m|a. This is weaker than demanding a special recurrence or integer coprimality, and explains the exact dependency: c,d together must generate 1 modulo m. Example m=5, (c,d)=(2,4) works with u=0,v=4 despite common factor 2. Dropping the modular hypothesis fails at m=6, a=3, (c,d)=(2,4). Formalize this small reusable unit, then parser/sector uniqueness and the cylinder boundary detector. Keep imported analytic estimates and their hypothesis checks distinct from the finite Lean layer.
