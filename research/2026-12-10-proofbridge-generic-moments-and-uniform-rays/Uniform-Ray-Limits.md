# Exact limits on an all-rays period and transient

Nolan Downard and Dot, December 10, 2026. This is a lower-bound and precedent audit for the uniform ray result. The earlier [fractional-ray packet](https://github.com/Sodelin/Research-Commons/blob/72111761c4c42742f3bf3eec24424bb0bee5c46f/research/2026-12-10-proofbridge-exact-fractional-ray/README.md) gave per-ray eventual periodicity; the [global correction packet](https://github.com/Sodelin/Research-Commons/blob/f91f6c3dfe7645ea47b6c140cc7f88385e1ccefc/research/2026-12-10-proofbridge-two-view-bounds/README.md#five-offset-correction-is-globally-finite-not-just-periodic-along-each-ray) already gave one period working eventually on every affine ray, without a claim of one common onset. The new distinctions below are the actual failure of a uniform onset on arbitrary affine translates and concrete period divisibility from the completed dual fans. No numerical upper bound, smallest period, or external priority is claimed. The standard background is [Ginsburg–Spanier](https://msp.org/pjm/1966/16-2/pjm-v16-n2-p09-p.pdf); for a wider parametric Presburger setting see [Bogart–Goodrick–Woods](https://discreteanalysisjournal.com/article/1254-parametric-presburger-arithmetic-logic-combinatorics-and-quasi-polynomial-behavior).

## Affine translates require a transient growing linearly with the intercept

Use the consecutive menu {0,1,2,3,4}; z=(p₀,p₃,p₄) are signed offset counts, N counts selected rows (half edge length), and H is the homogeneous asymptotic row slope. The [exact portal formula](https://github.com/Sodelin/Research-Commons/blob/432f16d49b17fe6ed99299cad46ba9082716bdae/research/2026-12-10-proofbridge-moment-and-flow-thresholds/Dual-Checks.md#one-extra-row-throughout-two-full-dimensional-cones) gives
```
N(z) = ℓ(z)−2 + [z₀−z₃−2z₄ ≠ −1],   ℓ(z)=−2z₀−z₃,
```
for all integer z in U₀+cone(A,C,E), where U₀=(−3,0,−1), A=(−2,0,−1), C=(−1,−2,1), E=(−1,0,−1).

For every T≥1 take the affine ray z_m=U₀+T E+m C, m≥0. Its defect argument is z₀−z₃−2z₄=−1+T−m, and H(z_m)=ℓ(z_m). To see the latter directly from the same published formula, use U₀=2A−E. Every positive multiple j z_m lies in U₀+cone(A,C,E), since
```
j z_m = U₀ + 2(j−1)A + j m C + [j(T−1)+1] E.
```
Thus N(j z_m)/j tends to ℓ(z_m), which is H(z_m). The actual error along the affine ray is
```
N(z_m)−H(z_m) = −2 if m=T, and −1 otherwise.
```
For **any** eventual positive period P on this ray the onset must exceed T: equality fails between T and T+P. The direction C is fixed and the intercept norm ||U₀+T E|| grows linearly in T. This rules out a direction- and intercept-independent onset over arbitrary affine rays, and shows that worst-case onset bounds linear in the fixed intercept norm have the right order. It does not contradict a uniform transient for the rays based at zero.

Even for zero-based rays, the uniform onset for the consecutive menu cannot be 1 or 2. On the [exact fractional ray](https://github.com/Sodelin/Research-Commons/blob/72111761c4c42742f3bf3eec24424bb0bee5c46f/research/2026-12-10-proofbridge-exact-fractional-ray/README.md), H(mz)=11m/2, the error at m=2 is −2, and every later error is −5/2 (odd m) or −3 (even m). No positive period can repeat the m=2 error.

## Every exposed rational slope denominator constrains a common period

If N(mv)−mH(v) has eventual period P, subtracting its two values at a sufficiently large m and at m+P gives the integer step N((m+P)v)−N(mv)=P H(v). Therefore the reduced denominator of H(v) divides P. The [diameter-six packet](https://github.com/Sodelin/Research-Commons/blob/b4197fb05687f18c4a1094428c4ba4449bc05038/research/2026-12-10-proofbridge-overlap-observation-and-diameter6/cycles/README.md#reproduction) already records this implication for its sample rays with denominators 15, 11 and 12.

For a known rational dual polytope one can force the reduced denominator of **every** vertex, not just that of a largest-denominator sample. Write a vertex as a/d with integer vector a and gcd(d,a₁,…,a_D)=1. Choose an integer residue vector v₀ with a·v₀≡1 mod d by Bézout. A vertex has a nonempty open cone of objectives that uniquely expose it. Pick an integer objective u in that open cone and choose v=v₀+jd u with j sufficiently large, so v lies inside the same cone and retains the residue. Then H(v)=a·v/d has reduced denominator d. This applies to the present full-dimensional profile lattices, where the displayed three coordinates are unrestricted integers. Thus the LCM of all reduced vertex denominators divides every common period across homogeneous integer rays on that menu.

Scanning the six published diameter-six fans gives:

| Offset menu | LCM of reduced dual vertex denominators |
|---|---:|
| {0,1,2,3,6} | 60 |
| {0,1,2,4,6} | 12 |
| {0,1,2,5,6} | 9240 |
| {0,1,3,4,6} | 2 |
| {0,1,3,5,6} | 12 |
| {0,2,3,4,6} | 6 |

In particular **one menu already forces a universal period divisible by 9240**, not just 11. The menu is {0,1,2,5,6}; its coordinate convention is z=(p₂,p₅,p₆), with p₀=p₂+4p₅+5p₆ and p₁=−2p₂−5p₅−6p₆. The following exact witnesses are primitive and can be evaluated directly against the public list of 64 slope forms for that menu:

| z | H(z) |
|---|---:|
| (−1,−8,7) | 54/5 |
| (0,−1,0) | 43/6 |
| (−1,−3,2) | 54/7 |
| (0,−6,5) | 63/8 |
| (−3,2,−1) | 51/11 |

Their denominator LCM is 9240. The conclusion is a necessity, **not** proof that 9240 itself is a period.

## Exact arithmetic replay

Run `python3 verify-period-floors.py diameter6-certificate.json`, using the immutable [original 274-vertex certificate](https://raw.githubusercontent.com/Sodelin/Research-Commons/b4197fb05687f18c4a1094428c4ba4449bc05038/research/2026-12-10-proofbridge-overlap-observation-and-diameter6/cycles/certificate.json). Its archived byte SHA-256 is `e2a9a188729b1d1bbbdf5d330039ff47dff6a0e1b0285c550deee69f5d1cf6bb`. The script checks the SHA, vertex denominator reductions, all five exact sample slopes and balanced full profiles, and finite arithmetic instances of the affine-delay identity. It does not rerun the previous fan or portal geometric certificates. Both lower deductions are hand proofs from the previously verified dependencies, with no new Lean claim.
