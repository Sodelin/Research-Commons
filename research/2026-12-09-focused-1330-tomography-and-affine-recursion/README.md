# 13:30 UTC: exact growth, four tails, and twin tomography

December 9, 2026. Six independent work lanes, followed by the requested pair of direct tomography tests and a non-twin crossover. Hand proofs and finite independent checks; no new Lean receipts. No claim of a twin-prime or integer abc proof.

## P1: simultaneous residue-discrepancy envelopes
1. **A.** Fix a predeclared prefix tree through depth m=O(log X). At each common depth/width group take the smoothed tests f_C of mass V_C whose supports have bounded overlap and satisfy ∫|f_C|²≪V_C. Local Cauchy–Schwarz gives Σ_C |⟨G,f_C⟩|²/V_C≪‖G‖²₂. This is a joint energy bound, not a union bound over cylinders.
2. **B.** Apply it to the common finite Fourier vector on the appropriate frequency ellipsoid, then apply the [previous residue Parseval step](https://github.com/Sodelin/Research-Commons/blob/e01128cc4eb5e14569f918b8516f66f4859cd7a4/research/2026-12-09-focused-1315-residue-slices-and-factor-determinant/README.md) for each node and sum the energies. Maximum over nodes is bounded by their squared sum. Thus one may select a node after seeing the residue, with no factor for the number of nodes, only the polylogarithmic grouping overhead.
3. **C.** This covers fixed prefix trees or shallow laminar families with the indicated smoothing and bounded overlap within groups; compare normalized discrepancy by √V_C and use worst smallest mass for simultaneous relative bounds where prime mass is of expected order. It does not support arbitrary overlapping node families or a pointwise progression PNT.

## P2: exact Bellman growth without increasing block size
4. **A.** On the [tagged 44-state checker](https://github.com/Sodelin/Research-Commons/blob/e01128cc4eb5e14569f918b8516f66f4859cd7a4/research/2026-12-09-focused-1315-residue-slices-and-factor-determinant/README.md) let U be one even-phase pair step (B=2), or the composition of two alternating odd-phase steps (B=4). Starting from f₀=1 on nonzero states, set f₁=U(f₀), f₂=U(f₁), and X(z)=(f₂−f₁)z+(Bf₁−f₂).
5. **B.** Each row and bit gives an affine line; take the winner at z=1 with ties to the greater slope and check that it has the greater or equal slope. It remains a winner for all z≥1. The exact replay below verifies U(X(z))=X(Bz) on all states and phases. Consequently f_n=X(B^(n−1))/(B−1). Maxima are 6·2^n−3 in the even phase, and (80·4^(n−1)−11)/3 and (91·4^(n−1)−10)/3 for the two odd macrosteps (n≥1).
6. **C.** Therefore growth is exactly 2 per digit pair in the relaxed Bellman calculation, giving local density Hölder exponent log₂(β²/4)=log₂(1+√3/2) by the same sibling-slice comparison. No claim of sharpness of the actual density or a prime theorem; the finite affine proof is not extrapolation from a large block.

## P3: exact first hits at every radix
7. **A.** Extend the binary four-candidate proof with radix B≥2, b=B−1, Q=B^(m+1), U=B^j, a=ε(z0−z) mod U and e=t+Qz−S_B(a). Consecutive cyclic low words change signed digit sum by at most B, so e is strictly increasing. Two ordinary candidates suffice: nearest legal z on each side of zero, with any low word not ending in digit b legal.
8. **B.** For each sign, cancel equal masses in positive and negative digits, then pack the requested signed mass in the earliest appropriate positions to capacity. For a=U−1 the parser guard is: if j even, digit j≤b−1; if j odd, digit j=b followed by digit j+1≤b−1 and adjusted demand e+b. Longer legal maximal runs can be shortened by removing an opposite-sign pair. These are capacity guards, not forced zeros outside binary.
9. **C.** On the exceptional coset e rises by QU, so its nearest two adjusted signs still suffice. Sequential replay matched 415 residues in ternary and base four. Counterexample to using the binary guard: B=3,m=j=1 with target numerator 10 mod27, whose first legal u=17 is ternary 122, with capped digit 1 rather than 0. This is integer first-hit computation, not prime behavior.

## T1: the product of gaps retains the exact factor labels
10. **A.** For H=(b−a)/2, K=(d−c)/2, P=HK, set u=a+H, v=c+K; then m=uv−P and uK−vH=±1. Therefore r=uK+vH satisfies r²=1+4P(m+P), and n=(r−1)/2 has consecutive partner n+1.
11. **B.** Because H,K are coprime and each divides its own member of that consecutive pair, gcd(P,n) and gcd(P,n+1) recover H,K as an unordered pair (all prime powers are assigned in full). H<K fixes orientation and recovers u,v and the original factors. Enforce all validity and primality checks afterward. Example m=144,P=24 yields 143=11·13 and 145=5·29.
12. **C.** Thus a valid (m,P) has at most one representation. The fixed-center inversion uses (2P+m−r)(2P+m+r)=m²−1, so potential P can be listed from the positive divisor pairs before validity checks. Exact uniqueness, not an aggregate lower bound.

## T2: aggregate the balanced short-fiber region
13. **A.** Represent the determinant aK−cH=±1 in SL₂(ℤ), flipping one fixed sign if needed. With all four prime factors between T^δ and T for fixed δ>0, all entries have norm O(T). The prime test is a(a+2H)c(c+2K). For odd ℓ, among determinant-±1 matrices the survival fraction is (ℓ−1)²(ℓ−2)/[ℓ(ℓ²−1)]: choose the first column with a and a+2H both nonzero, then the second column has ℓ choices and exactly two separate forbidden roots.
14. **B.** Apply [Gorodnik–Nevo, Example 4.3 and Theorem 5.1](https://www.math.uzh.ch/gorodnik/papers/GN2-final.pdf#page=22), for Hilbert–Schmidt balls and arbitrary congruence cosets; SL₂ norm-ball volume ≍T². Summing per-class power-saving errors over O(d³) residues gives sufficient level at small fixed sieve radius T^ε (ε<δ). The standard dimension-four upper sieve gives O(T²/log⁴T).
15. **C.** This covers short and singleton fibers together in the balanced region. For T=√X(log X)^B, B<1, it is o(X/log²X) in the cube-root rough case. The full rough region allows factors up to O(X^(2/3)); this ball bound cannot handle that scale. No claim beyond the balanced region.

## T3: recover only the target cell by a cut
16. **A.** In the graph of allowed paired labels, row/column totals give the signed incidence map. Its kernel is generated by alternating cycles. The PP edge is determined for every table iff it is a bridge: if it lies on a cycle, the alternate matchings give equal margins and different target count.
17. **B.** For exact integer margins r,c and allowed graph E, let E′ delete PP. The exact least possible PP in this relaxed table, assuming feasibility, is max(0, max [r(A)−c(N_E′(A))]), over left sets A containing P with no right P neighbor in E′. Cap PP by λ and use max-flow/min-cut; only these cuts acquire λ. Integrality gives attainment without assuming that every relaxed table is realizable as actual prime arithmetic.
18. **C.** Non-target joint cell measurements recover PP universally iff their deletion cuts every alternate path joining the PP endpoints. The minimum number of exact cell readings is the ordinary minimum edge cut in E′. This is a quantitative version of [discrete tomography switching components](https://math.unideb.hu/sites/default/files/inline-files/disctom8.pdf), not an assertion that the arithmetic cells have been certified globally.

19. **Overview.** The balanced fiber bound is the first of these two fiber estimates that sees singleton fibers en masse. The tomography route targets PP alone rather than reconstructing every joint cell.
20. **Next.** For the positive certificate, compute independently certified mixed-cell capacities; the earlier SS upper bounds alone need not force positive PP. For the adversarial route, look for combinations of switches that defeat the new view even though single switches cannot.

## Follow-through: the two direct tests and one general connection

**A: Uncertain totals and bounded cells.** Form a circulation with source-to-row and column-to-sink margin intervals, row-to-column cell intervals, and a return edge bounding the total. If feasible before changing e=PP, then the exact minimum target is max(l_e, max_{S:e enters S}[ℓ(out S)−Σ_{a entering S,a≠e}u_a]). This follows by replacing the upper bound on e with λ and applying the circulation cut criterion ℓ(out S)≤u(in S); all cuts not entered by e are unchanged. Integer capacities give integer attainment. Example total 10, lower bounds 3 and 4 on rows P,A, upper 4 on column Q, caps P→R≤1,A→R=0,A→P≤1: those two rows force 7, and at most 4+1+0+1 can evade PP, hence PP≥1. Exact enumeration found 84 feasible tables, minimum 1; the attaining table has rows (1,1,1), (1,3,0), (0,0,3). This is a model control with imposed caps, not prime data.

**B: A measurement that sees an actual arithmetic switch.** A first-moment-balanced switch has four corners SS at m₀, SP at m₀+Wp·u, PS at m₀+Wq·v, and PP at m₀+Wp·u+Wq·v, in one wheel class modulo W sharing finite IDs p,q respectively. Here u,v are nonzero integers. The difference of the diagonal sums of squared centers equals 2W²pq·uv, never zero. For the [actual four-center witness](https://github.com/Sodelin/Research-Commons/blob/41cd30dc27a492c5607b0ff438dfc07aa18f7c93/research/2026-12-09-six-information-floor-audits/README.md) it is exactly 269,825,232,600 (u=v=1). Multiple switches can cancel; this is not global reconstruction. Separately, a finite ID p>L/W occurs at most once in a wheel window of diameter L and has degree at most one in the graph of *actual* support. This need not hold in a relaxation that allows several alternative labels per center. A real four-cycle using only composite sides survives cube-root roughness, verified at centers 269448, 313758, 364788, 424218 in phase 18 mod 210, so large windows do not become forests automatically.

**General connection: polynomial abc as a certificate benchmark.** For nonzero pairwise coprime polynomials A+B=C over characteristic zero, not all constant, let d=max degrees, e=min degrees, N=deg rad(ABC), W=A′C−AC′, D=gcd(ABC,(ABC)′). The derivative drops each repeated-factor order by one, so D|W; write W=DQ. Then exact slack N−d−1=deg Q+(d+e−1−deg W). The second summand is nonnegative by expressing the same Wronskian with the smallest and a largest degree polynomial (or any pair when tied). A Bézout identity for D and exact division W=DQ certify both terms without factoring. This repackages the [known Mathlib Mason–Stothers theorem](https://leanprover-community.github.io/mathlib4_docs/Mathlib/NumberTheory/FLT/MasonStothers.html), not a new Lean proof. For (x^n,1,x^n+1) the slack is zero in characteristic zero; modulo a prime dividing n all derivatives vanish and the same certificate fails. Neither argument transfers the derivative identity to integer abc.

## P2 exact replay extension

Append to the graph construction through P in the referenced 13:15 note. Wrap in a function or replace the last return with console.log.

```js
const cert=[];
for(const [phases,B] of [[[-1],2],[[1,0],4],[[0,1],4]]){
  const tagged=(p,d,e)=>(p<0?d:p*d+e)%2;
  const U=f=>phases.reduce((v,p)=>P.map(xs=>{let g=[0,0];for(const [k,d,e] of xs)g[tagged(p,d,e)]+=v[k];return Math.max(...g)}),f);
  const f=U(S.map((_,i)=>+nz(i))),g=U(f);
  const X=g.map((x,i)=>[x-f[i],B*f[i]-x]);
  const V=phases.reduce((v,p)=>P.map(xs=>{
    const g=[[0,0],[0,0]]; for(const [k,d,e] of xs){let x=g[tagged(p,d,e)];x[0]+=v[k][0];x[1]+=v[k][1]}
    const [a,b]=g.sort((x,y)=>(y[0]+y[1])-(x[0]+x[1])||y[0]-x[0]);
    if(a[0]<b[0])throw Error('line crosses after z=1');return a;
  }),X);
  if(!V.every((x,i)=>x[0]===B*X[i][0]&&x[1]===X[i][1]))throw Error('not invariant');
  const [w,c]=X.slice().sort((a,b)=>b[0]+b[1]-a[0]-a[1]||b[0]-a[0])[0];
  if(X.some(x=>x[0]>w))throw Error('max line crosses');
  cert.push([B,w,c]);
}
return cert;
```
