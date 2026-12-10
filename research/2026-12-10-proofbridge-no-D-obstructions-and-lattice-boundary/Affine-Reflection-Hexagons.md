# Fixed-four degree-eight Lipschitz stability at affine-reflection central hexagons

Nolan Downard and Dot, December 10, 2026.

**Claim.** Let S = {(1,0), (0,1), (2,1), (−1,2)} be the original four Gardner normal vectors. These specify X-ray directions perpendicular to the normals; this four-element projective set is invariant under taking perpendiculars, so it is the same Gardner menu. For a > 1/2 let P(a) have cyclic vertices
\[
 (1,0),(0,1),(-a,a),(-1,0),(0,-1),(a,-a).
\]
At every reference strict hexagon congruent to an invertible affine image of P(a), actual directional moments \(\int_K(n\cdot x)^d\,dx\), \(n\in S\), \(0\le d\le 8\), are locally Lipschitz in Hausdorff inverse distance. More precisely, there are a neighborhood U of the reference and C < infinity such that for any two strict hexagons K,L in U,
\[
 d_H(K,L)\le C\,\max_{n\in S,\;0\le d\le8}
 \left|\int_K(n\cdot x)^d\,dx-\int_L(n\cdot x)^d\,dx\right|.
\]
The competitors need not be centrally symmetric, reflection symmetric, anchored, knot-separated, or in the same projected knot ordering. The reference can have any projected ties. If full X-rays rather than these moments are given, bounded support makes each moment difference at most \(C_0\) times its profile L1 discrepancy. This claim is local, not global injectivity of the truncated data or a result for every strict central hexagon.

**Scope relative to previous results.** The two support vertices in an untied projection of a central hexagon are always opposite, not adjacent. The proof works when all four directions have exactly the same opposite extrema and the ratio studied in the previous common-extrema analysis is identically one. It also works with a single collided view. Examples: take physical points A=(100,60), B=(51,31) or B=(50,31), and C=B−A, making the vertices (A,B,C,−A,−B,−C). In both cases A and −A are the four extrema. The first case has all four views untied and the second exactly one collided view.

## 1. Parity removes six dimensions, including tied views

Use the **degree-nine tangent injectivity theorem** for all strictly convex hexagons with these four fixed normals (the prior universal result, not just exact X-ray uniqueness). See the public packet [Hexagon Lipschitz Stability](https://github.com/Sodelin/Research-Commons/blob/feac017029e6da4fb5e662f8bcf5d78efc9ba6f0/research/2026-12-10-proofbridge-strict-polygons-and-cycle-overhead/Hexagon-Lipschitz-Stability.md). The other finite-certificate ingredients below are given separately.

Fix the reference center as origin; binomial translation changes each ray's truncated moments by an invertible triangular map. Write the vertices as p_i, i modulo 6, with p_(i+3)=−p_i. Reflection acts on velocities as (Jh)_i=−h_(i+3). At this reference the directional moment derivative \(L_{n,d}\) satisfies
\[
 L_{n,d}(Jh)=(-1)^d L_{n,d}(h).
\]
This follows by reflecting the actual moving polygon and cyclically relabeling, so no projected-knot assumption is involved.

If the truncated degree-eight derivative annihilates h, it also annihilates \(h^{E}=(h+Jh)/2\) and \(h^{O}=(h-Jh)/2\) separately: the former is seen only by even and the latter only by odd rows. In particular \(h^E\) has zero odd degree-nine derivative too. The known degree-nine tangent theorem therefore gives \(h^E=0\). We are left with \(h_{i+3}=h_i\).

Move the remaining velocity to the P(a) coordinates. Under an invertible linear map T, change of variables multiplies the moments and derivatives by \(|\det T|\) and replaces n by \(T^{\mathsf T}n\). These four transformed projective directions are distinct. Thus the homogeneous directional derivative polynomials \(B_1(U,V)\) and \(B_3(U,V)\) vanish identically if the four measurements vanish. The odd degree-five and degree-seven polynomials vanish at each of the four transformed projective directions, even if one is U=0.

## 2. Six-by-six exact reduction

All 20 ordered triple determinants of P(a) have values in \(\{1,2,2a,2a-1,2a+1\}\); each is positive under a>1/2. Let the six coordinates of the paired velocity be \(u=(h_{0x},h_{0y},h_{1x},h_{1y},h_{2x},h_{2y})\). For an oriented edge \(p_i p_{i+1}\) with displacement (dx,dy), its contribution to \(B_d\) is
\[
 \int_0^1 ((1-s)\ell_i+s\ell_{i+1})^d
 \big[(1-s)(dy\,h_{ix}-dx\,h_{iy})+
           s(dy\,h_{i+1,x}-dx\,h_{i+1,y})\big] ds,
 \qquad \ell_i=Up_{ix}+Vp_{iy}.
\]
This is the boundary variation formula: the outer normal times edge length is (dy,−dx), and the moving edge interpolates the vertex velocities. The two integrals multiplying endpoint velocities have exact weights
\[
 \frac{d-k+1}{(d+1)(d+2)} \ell_i^{d-k}\ell_{i+1}^{k},
 \qquad
 \frac{k+1}{(d+1)(d+2)} \ell_i^{d-k}\ell_{i+1}^{k}
\]
summed over k=0,…,d, by elementary beta integration.

For M the coefficient matrix of \(B_1\) then \(B_3\) in descending powers of U, those weights give the exact identity
\[
 \det M=\frac{(2a-1)(2a+1)(2a^2-a-2)(20a^3-11a-2)}{18000}.
\]
If this determinant is nonzero there is no surviving paired velocity. For the exceptional cases set \(q=2a^2-a-2\), \(r=20a^3-11a-2\). Each has one root >1/2, and both are irreducible over Q. Here is the finite certificate for these cases, computed in the corresponding field Q[a]/(q) or Q[a]/(r). The minor deletes zero-based row 0 and column 5.

| Case | Nonzero minor | A spanning kernel velocity u in coordinate order above | gcd in V of \(B_5(1,V),B_7(1,V)\) |
|---|---|---|---|
| q | \(17a/250+4/75\) | \((1/8-5a/4,7a/4-3/8,7a/4-3/8,1/8-5a/4,1,1)\) | V+1 |
| r | \(2a^2/625+17a/12000-3/10000\) | \((-11a^2+8a+9/4,-19a^2+8a+9/4,19a^2-8a-9/4,11a^2-8a-9/4,-1,1)\) | V−1 |

Use the accompanying replay to regenerate every row and verify the determinant, minors, null vectors, and monic gcd by coefficient-level field arithmetic. Since the fields embed at their strict real roots, the identities and the gcd exclusion pass to those roots. In each case the coefficient of \(V^5\) in \(B_5(1,V)\) is also nonzero in the field, so U=0 is not a common root. There is only one common projective root, not four. This rules out a nonzero paired h in either exceptional case.

## 3. Passing from full-rank tangent to the claimed estimate

The strict cyclic sextuples near the reference form an open vertex-coordinate chart. A nearby strict hexagon has a unique cyclic match to the reference after the neighborhood is small: expose each reference vertex by a direction, force a nearby extreme vertex of the competitor into each of six disjoint neighborhoods, and there are only six vertices. Moment functions are smooth (indeed polynomial in a strict CCW chart, by a signed triangle integration formula), also across projected level collisions. An injective derivative at the reference has a positive least singular value σ. In a sufficiently small convex ball in this chart, the operator norm of the Jacobian difference from its value at the reference is less than σ/2. Along a coordinate line segment, integration and the triangle inequality give a lower Lipschitz bound σ/2 for moment-vector differences relative to coordinate distances. Convex hull comparison gives Hausdorff distance at most the maximum matched vertex distance. This proves the stated local, pairwise estimate. Uniformity on compact subfamilies follows from continuous derivative and common compact strict margins, after taking finite charts. For the L1 statement use Fubini and the bounded projected support in this neighborhood.

## 4. Genuine low-degree obstruction at the two exceptional parameters

The displayed nonzero paired velocities annihilate the derivative of **complete mixed moments through degree four**, even if arbitrarily many angular measurements are supplied: degree 1 and 3 vanish identically by construction, and the even degrees vanish by odd parity. This is not just a deficiency of the fixed four directions.

At either exceptional reference let \(P_t=\operatorname{conv}\{p_i+t h_i\}\) and \(P_{-t}=\operatorname{conv}\{p_i-t h_i\}\). For small t both polygons are strict; \(P_{-t}=-P_t\) by pairing. Their even moment differences are identically zero. Their odd moment differences through degree four are \(O(|t|^3)\), since the moments in t are polynomial, differences pick out odd coefficients, and the linear coefficients vanish. In fact the first horizontal raw moment has a nonzero t³ coefficient: \(79a/48+37/96\) modulo q, and \(356a^2/3-3544a/75-341/25\) modulo r. The exact replay verifies these. The first moment difference vector is nonzero at cubic order and cannot be lost by all four nonparallel directions, so the observed error order for these pairs is exactly \(\Theta(|t|^3)\).

On the other hand, choose a vertex with \(h_i\ne0\) and a unit direction in the interior of its normal cone with nonzero dot product with \(h_i\). It continues exposing the matched vertex for ±t, and the absolute support-function difference is \(2|t||n\cdot h_i|\). Hence \(d_H(P_t,P_{-t})\ge c|t|\). No pairwise local inverse estimate with exponent >1/3 can hold for moments through degree four on all strict hexagons near either exceptional reference, even using complete mixed moments. This does not claim that exponent 1/3 suffices there, or an obstruction for full X-ray profiles.

**Verification.** Exact Python/SymPy replay verified the symbolic determinant and minors, both irreducible exceptional factors and their strict-root counts, their full field gcds and nonzero horizontal cubic coefficients. It also checked strictness and exact degree-eight ranks modulo 1000003 for the two distinct physical fixtures. The proof is mathematical with a reproducible exact finite algebra check, not a Lean kernel claim. Companion source SHA-256: 4516337a391de7764b2886a4198158edd62c6a3628aca25a8a841af20ce3961d.
