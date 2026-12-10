# A sharp universal three-summary inverse for arbitrary convex bodies via their gauge

For any fixed positive-area planar convex body \(P\), two centroid coordinates and one reference-calibrated **continuous linear expectation** identify oriented \(P\) among all positive-area convex bodies, with no vertex cap. This expectation uses the Minkowski gauge, so is **not asserted polynomial**. Two arbitrary continuous linear expectation summaries can never determine this target in the unrestricted convex-body class; hence three is exactly optimal. For arbitrary strict \(N\)-gon targets, \(N\ge4\), the same lower bound holds even within at-most-\(N\)-gons, not just regular targets. At every polygon the gauge menu has a globally valid, sharp pointwise cubic-root residual exponent, with no competitor area floor.

## 1. One centered gauge score

Center \(P\) at zero and let \(\gamma_P(z)=\inf\{s>0:z\in sP\}\) be its gauge. With \(Q\)'s centroid fixed to zero by the first two rows, measure
\[
\mathcal F(Q)=\mathbb E_Q\left[\gamma_P(Z)^4-\frac43\gamma_P(Z)^2+\frac13\right].
\]
This is linear in the uniform probability law and reference-dependent. In polar coordinates let \(w(d\theta)=\rho_P(\theta)^2\,d\theta/(2|P|)\) and \(S(\theta)=(\rho_Q(\theta)/\rho_P(\theta))^2\). Then \(w\) is a probability and polar integration gives
\[
\mathcal F(Q)=\frac{\mathbb E_w[S(S-1)^2]}{3\mathbb E_w S}\ge0.
\]
Both bodies contain zero in their interiors, so equality forces \(S=1\) in every direction by radial continuity. Thus the exact three-summary fiber is the oriented \(P\).

## 2. Small-residual localization, including thin bodies

Suppose \(\mathcal F(Q_j)\to0\) for centered bodies. The gauge is comparable to Euclidean norm, and its quartic term dominates its quadratic term, so a bounded score bounds the normalized fourth radial moment. This uniformly bounds vertices and supports by the concave marginal width estimate \(\mathrm{width}\le\sqrt{24}\sigma\). Take a Hausdorff subsequence \(Q_j\to Q_0\), and a weak subsequence of uniform probabilities; the latter is supported in \(Q_0\). At positive-area limits the normalized integrals converge and the equality result identifies \(P\).

The area-zero case is impossible. Indeed under the angular probability weighting \(S\,dw/\mathbb E_w S\) of a uniformly sampled point in \(Q_j\), the squared gauge value is distributed as \(S U\) with \(U\) independent uniform on \([0,1]\). The displayed score shows that \(S\) tends to one in \(L^2\) under that weighting; hence \(\gamma_P(Z_j)^2\) converges in law to uniform on \([0,1]\). A point limit is immediately impossible. For a segment limit, project along its line. The weak projected law is a concave interval density, or a point if the projected interval collapsed: this follows by the triangular-tent mixture representation, taking subsequential limits of support endpoints and mode laws. Nonconstant limiting gauge excludes the point case. The projected mean is zero, so zero lies in the interior of the interval and its density is continuous and strictly positive there. Along the line \(\gamma_P(z)\) is a positive multiple of distance on each half ray. Consequently the probability of \(\gamma_P(Z)\le t\) is bounded below by a positive constant times \(t\) near \(t=0\), contradicting the required \(t^2\) from uniform squared gauge. Thus every sufficiently small residual competitor is Hausdorff-near \(P\), with no area-floor premise.

If the two centroid rows are noisy by \(O(\delta)\), the same positive quartic leading growth bounds raw support (means are bounded and centered widths are bounded by variance). Translate by the \(O(\delta)\) centroid offset; the gauge is globally Lipschitz since \(P\) contains a disk about zero and the gauge is subadditive. The score changes by \(O(\delta)\) on the bounded support. The centered argument therefore applies.

## 3. Cubic-root rate and polygon sharpness

In a fixed Hausdorff neighborhood of \(P\), the competitor has a uniform inner/outer radius and both radial functions are uniformly Lipschitz. One proof is \(\rho_Q(\theta)=1/h_{Q^\circ}(\theta)\), using the uniformly bounded polar body and a support denominator bounded away from zero. Thus \(S\) is uniformly Lipschitz, bounded above and below, and \(w\) has a density bounded below. If \(\|S-1\|_\infty=h\), an angular interval of length at least \(c h\) has \(|S-1|\ge h/2\), so the displayed score is at least \(c'h^3\). Hausdorff distance is bounded by the maximal radial discrepancy and therefore by \(C h=O(\delta^{1/3})\).

For polygon \(P\), clip one vertex along an inward line at depth \(t\) perpendicular to a normal in the interior of that vertex's normal cone. The removed corner is a triangle of diameter \(O(t)\) and area \(O(t^2)\); the clipped body is at Hausdorff distance \(\Theta(t)\), and the radial ratio differs by \(O(t)\) on an angular arc of length \(O(t)\), giving gauge score \(O(t^3)\). Restore centroid zero by a translation of size \(O(t^2)\). Radial functions change uniformly by at most \(O(t^2)\) under this translation (uniform inner/outer radii and Hausdorff-to-radial equivalence). Thus the translated radial discrepancy is \(O(t)\) on that arc and \(O(t^2)\) elsewhere, still yielding \(O(t^3)\) score and order \(t\) distance. This proves sharpness for every polygon, with only one additional vertex needed.

## 4. Unconditional sharp summary count

For arbitrary continuous tests \(f_1,f_2\), center the target at any interior point. Its complementary central half-bodies both have smaller area. If neither ever matches the target pair, their normalized expectation errors give an odd circle map, hence nonzero winding. Homothetically deform all such halves to a fixed point \(z_0\) where the test pair differs from the target. For all positive sizes these remain smaller convex bodies; if none matches, the degree is preserved, but for sufficiently small size the entire loop is contained in a short arc and has zero degree. Contradiction. This is the companion winding argument and applies to any convex target, with no regularity assumption on its boundary.

For an arbitrary strict \(N\)-gon with \(N\ge4\), choose the cut center at the intersection of the two diagonals of some four-vertex subquadrilateral. Each open half-plane through that center contains at most one endpoint of each of these two crossing pairs, hence at most \(N-2\) strict vertices total. Adding the two cut endpoints still gives at most \(N\) vertices. Thus the same lower argument respects the original polygon cap for any such target. The two-polynomial construction for triangles also extends to any nondegenerate triangle: choose the first normal perpendicular to one median, so the chosen vertex has centered level zero and the other levels are distinct negatives of each other, precisely the regression construction's hypothesis.

The upper arbitrary-target gauge summary is genuinely continuous, not polynomial unless specialized further. No arbitrary polygon polynomial compression theorem is asserted here.
