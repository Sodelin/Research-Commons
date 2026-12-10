# Sharp cubic-root stability with one extra simplex vertex

For a fixed oriented \(d\)-simplex, \(d\ge2\), take the \(d\) calibrated facet-to-apex normals and normalized moment degrees \(1,2,3\). Among convex competitors with at most \(d+2\) extreme vertices, the local pointwise Hausdorff modulus is \(O(\delta^{1/3})\), **sharp**. It also holds globally for sufficiently small residual under a positive volume floor. The [d-dimensional one-extra-vertex corner-join clipping sequence](simplex-rays-one-extra-cuberoot-obstruction.md) gives the lower exponent. This completes the upper beyond the previously verified all-low split chart. The generic area-free quantitative block alternatives near collapsed bodies remain a separate weaker bound.

Use affine reference coordinates \(P=\operatorname{conv}(0,e_1,\ldots,e_d)\). Exact cap-free uniqueness and compactness at a volume floor reduce the global-with-floor statement to the local one. The exact-simplex subcase already has square-root stability. The [companion all-low split lemma](simplex-one-extra-all-low-chart-sharp.md) gives cube root when both split vertices tend to zero. Here we handle the other accumulation possibilities.

## 1. Near-reference anchors and a formula for the cubic influence

Along a potentially bad local sequence set \(h=d_H(Q,P)\), select one anchor vertex near every reference corner, and write \(S\) for their simplex, \(w\) for the extra vertex. Each anchored vertex is \(O(h)\) from its corner by evaluating independent exposed normals interior to its cone (if two vertices are near the same corner, initially choose a nearest one, which is \(O(h)\) from that corner by the original corner's Hausdorff proximity and exposed-cone geometry). In the high-split case below we choose the higher of the two measured-apex candidates; it too is \(O(h)\) from that corner since its actual projected height is \(1+O(h)\) and \(P\)'s slices there are \(O(h)\) from that corner. Set \(\Lambda=\sum_j(-\alpha_j)_+\) for the barycentric coordinates \(\alpha_j\) of \(w\) in \(S\). It is \(O(h)\), and \(\operatorname{dist}(w,S)=O(\Lambda)\), by removing the negative coordinates and renormalizing the rest. The exact volume triangulation of \(Q\) is \(S\) plus the simplices obtained by replacing vertex \(j\) by \(w\) whenever \(\alpha_j<0\). Their relative volumes are \(-\alpha_j\). Formulae below use a normalized convex combination with divisor \(1+\Lambda\).

For the reference one-dimensional marginal \(g_1=\operatorname{Beta}(1,d)\), the differential test for standardized skew (times its fixed positive variance factor) is the polynomial
\[
p_d(x)=x^3-\frac6{d+3}x^2+\frac6{(d+2)(d+3)}x .
\]
This follows by differentiating centered third moment divided by variance to the power \(3/2\); its expectation under \(g_1\) is zero. For simplex vertex projection levels \((1,z,0,\ldots,0)\),
\[
\mathbb E p_d=\frac{6z^2(z-1)}{(d+1)(d+2)(d+3)}.
\]
Also \(p_d(0)=0\). These identities require only the first three simplex complete-homogeneous moment formulas.

## 2. If the extra vertex tends to a nonvertex, the estimate is square root

A limit of an extra vertex lies on the reference boundary (if interior it eventually lies in the anchor simplex). If the limit is not a vertex, in some measured coordinate \(i\) its limit level \(z\) is strictly between zero and one. The corresponding barycentric coordinate is strictly positive for all sufficiently close bodies, so that coordinate's high anchor vertex \(q_i\) is never removed in the exterior triangulation. Each exterior cell has skew influence tending to the strictly negative value in the displayed formula. The standardized skew difference from the anchor is therefore at most \(-c\Lambda\), by Taylor in the small mixture mass, with the limiting influence uniformly negative across the finite facet choices. The anchor simplex cannot have larger standardized skew than the calibrated cone extremum (the earlier exact simplex sphere inequality). Thus \(\Lambda=O(\delta)\). The anchor moments differ from the competitor by \(O(\Lambda)\), hence its local simplex square-root stability applies, and \(Q\) is also square-root close. This argument is subsequential for each nonvertex limit, which is sufficient for the final local uniform bound by compactness.

## 3. If a measured high apex splits, its own ray controls exterior mass quadratically

Suppose the extra and a matched vertex approach \(e_r\), \(r\ge1\). Use the higher of these two in coordinate \(r\) as the anchor vertex; let the lower tip be the extra \(w\). Its barycentric coordinate at that anchor apex is near one, so no exterior cell removes the apex. Internally affine-normalize this anchor's \(r\)-projection to have the reference mean and variance. This preserves standardized skew and the ordering of the two tips. Let \(\eta\) be the Euclidean norm of the anchor low levels and \(s\ge0\) be the gap between the two high levels in these normalized units. The anchor high level is \(1+O(\eta^2)\): the mean fixes the sum of the anchor low levels as minus the high shift, and the second raw moment then gives \(2(\text{shift})+O(\text{shift}^2+\eta^2)=0\).

For variance \(V\) and centered cubic \(M\), use the dimensionless contrast \(D=(V/V_*)^3-(M/M_*)^2\) relative to \(g_1\). Its differential at \(g_1\) is \(-2/M_*\) times integration against \(p_d\). The anchor contrast is at least \(c\eta^2\) by the earlier nondegenerate quadratic skew extremum on the fixed mean/variance simplex sphere.

At the unperturbed exterior levels \((1,1,0,\ldots,0)\) the marginal is \(g_2=\operatorname{Beta}(2,d-1)\). Direct expansion of the first three moments for \((g_1+\Lambda g_2)/(1+\Lambda)\) gives zero linear contrast and positive quadratic coefficient \(6(d+1)^2/[d(d-1)]\) in \(\Lambda\). There is also no first-order \(p_d\) contribution from disturbing the low levels in any exterior cell: differentiating the first three simplex moments with respect to a low level at \((1,1,0,\ldots,0)\) gives \(18-24+6=0\) over the common denominator \((d+1)(d+2)(d+3)\). Lowering the extra high level by \(s\) produces a strictly negative \(p_d\) contribution to first order, by differentiating \(6z^2(z-1)\) at \(z=1\). Consequently
\[
D_Q\ge c\eta^2+c'\Lambda^2+c''\Lambda s
\]
for sufficiently small chart. In detail, expand the smooth contrast about the mixture of \(g_1,g_2\): the anchor-only raw moment difference is only its cubic \(O(\eta^2)\) and has the positive reference differential; each exterior raw moment vector changes by \(O(\eta+s)\), and its reference differential contributes a positive multiple of \(s\) plus \(O(\eta^2+s^2)\) (the anchor high shift is \(O(\eta^2)\)). The change of the differential at the base mixture is \(O(\Lambda)\); the Taylor remainder is quadratic in \(O(\eta^2+\Lambda(\eta+s))\). Thus all additional errors are absorbed by the three positive terms as \(\eta,\Lambda,s\to0\). The measured contrast is \(O(\delta)\), giving \(\Lambda=O(\sqrt\delta)\).

## 4. Recover the anchor shape in a high-split chart

For any other measured coordinate \(i\ne r\), all anchor coordinate levels are \(O(h)\) from their reference levels. The extra level \(w_i\) lies in \([0,1]\) up to \(O(h)\). If an exterior cell removes a low vertex in this coordinate, its reference influence is \(6z^2(z-1)/((d+1)(d+2)(d+3))\le0\), with \(z\) the clipped extra level in \([0,1]\), and the actual influence differs by \(O(h)\). If instead it removes the high vertex \(q_i\), its barycentric coordinate is negative; this implies \(w_i\le O(h)\) since the other anchors have low levels \(O(h)\) and bounded barycentric coefficients. Then all that exterior cell's levels are \(O(h)\), and its influence is \(O(h)\) by \(p_d(0)=0\). At the anchor itself the same polynomial expectation is \(O(h)\). Therefore the competitor-minus-anchor standardized skew increment in each such coordinate is at most \(C(\Lambda h+\Lambda^2)=O(\Lambda h)\), since \(\Lambda=O(h)\). The anchor skew deficit is thus \(O(\delta+\Lambda h)\). Its first two moments differ from the competitor by \(O(\Lambda)\), as the added cells have bounded support. The earlier simplex stability by per-ray extremum and pairing now gives
\[
d_H(S,P)\le C\bigl(\delta+\Lambda+\sqrt{\delta+\Lambda h}\bigr).
\]
The \(r\)-row is also controlled because its anchor deficit and mean/variance errors were bounded above. Since \(d_H(Q,S)=O(\Lambda)\) and \(\Lambda=O(\sqrt\delta)\), this implies \(h\le C\sqrt\delta+C\delta^{1/4}\sqrt h\), and Young's inequality yields \(h=O(\sqrt\delta)\).

## 5. Combine charts

If a uniform local cube-root bound failed, pass to a sequence of extra-vertex limits. A nonvertex limit or a measured high vertex limit yields square-root by the arguments above, and an all-low limit yields cube-root by the companion chart proof, each with constants on its sufficiently small neighborhood. This contradiction proves the local cube-root bound. The previously frozen two-face corner cut at the all-low corner yields sharpness with exactly one extra vertex. No sharp global modulus to degenerate block branches is claimed here.

## Why the global volume floor is needed

For small \(\epsilon>0\), the full-dimensional simplex
\[
Q_\epsilon=\operatorname{conv}(0,(1,\dots,1),\epsilon e_2,\dots,\epsilon e_d)
\]
has, on each calibrated coordinate, vertex levels tending to one high value \(1\) and \(d\) zeros. Therefore its normalized moments tend to those of the reference in each chosen view. But \(Q_\epsilon\) tends in Hausdorff distance to a diagonal segment rather than to the reference simplex, and its volume tends to zero. This does not affect local stability or exact uniqueness.
