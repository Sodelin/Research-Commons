# One extra vertex already destroys square-root stability of the calibrated simplex rays

In every dimension \(d\ge2\), allow at most \(d+2\) extreme vertices in the competitor. For the calibrated \(d\) facet-to-apex normals and probability-normalized rows of orders \(1,2,3\), **no pointwise Hausdorff exponent greater than \(1/3\)** is possible near the reference simplex, even at a fixed positive volume floor. This contrasts with the sharp square-root rate within the exact simplex cap. Exact uniqueness of the calibrated ray menu still holds among all convex bodies. No matching cubic-root upper bound for the one-extra-vertex cap is asserted here.

## A two-face corner truncation gives exactly one extra vertex

Work in the affine reference chart \(P=\operatorname{conv}(0,e_1,\ldots,e_d)\), where the measured projections are its \(d\) coordinates. In the two-face \(\operatorname{conv}(0,e_1,e_2)\), remove the small triangle \(\operatorname{conv}(0,t e_1,t e_2)\), retaining the convex quadrilateral. Join that quadrilateral to the complementary vertices \(e_3,\ldots,e_d\) (with an empty join factor for \(d=2\)). The competitor has exactly \(4+(d-2)=d+2\) extreme vertices. The removed region, up to common faces, is the join of the little triangle and the same complementary vertices. It is an affine simplex of volume fraction \(t^2\) relative to \(P\), since only its two selected columns were scaled by \(t\). In the removed region, coordinates 1 and 2 are \(O(t)\). Every other coordinate has *exactly the same normalized marginal* on the removed region as on the full reference, by uniform simplex barycentric integration (that coordinate is unchanged as the barycentric coefficient of the same complementary vertex). Therefore those \(d-2\) coordinate profiles are unchanged in the retained competitor.

The Hausdorff displacement is of order \(t\): the origin is cut away by the supporting inequality \(x_1+x_2+t\sum_{j\ge3}x_j\ge t\), and the lost region is within \(O(t)\) of the retained body since this is a join of the corresponding two-face pieces. The volume tends to \(|P|\).

## Why the selected cubic residuals start at order three

On either selected coordinate the reference law has density \(d(1-x)^{d-1}\) on \([0,1]\), mean \(\mu=1/(d+1)\), variance \(V=d/((d+1)^2(d+2))\), and centered third moment
\[
M_3=\frac{2d(d-1)}{(d+1)^3(d+2)(d+3)}.
\]
The first variation of its standardized skewness with respect to normalized probability mass perturbation is, up to the positive factor \(V^{-3/2}\), integration against
\[
p_d(x)=(x-\mu)^3-3V(x-\mu)
 -\frac{3M_3}{2V}\big((x-\mu)^2-V\big)-M_3
 =\frac{x\big((d+2)(d+3)x^2-6(d+2)x+6\big)}{(d+2)(d+3)} .
\]
In particular \(p_d(0)=0\). The deleted mass fraction is \(t^2\), all its selected coordinate values are \(O(t)\), and the normalized first-order skew perturbation is \(O(t^3)\); the Taylor remainder in the raw moments is \(O(t^4)\). Now independently translate and positively rescale coordinates 1 and 2 to match their exact reference means and variances. These adjustments are \(O(t^2)\), preserve standardized skewness, and leave the unchanged other coordinate profiles untouched. Consequently the two raw cubic residuals are \(O(t^3)\), all other reported rows are exact, and Hausdorff displacement remains order \(t\). This proves the cubic-root lower obstruction for the calibrated actual-ray menu under one extra vertex.

For comparison, if one allows \(d-1\) extra vertices, one can truncate the full all-low apex directly. That removes a genuinely \(d\)-dimensional corner of volume \(O(t^d)\) whose all coordinate values are \(O(t)\); the same calculation then gives a stronger obstruction, residual \(O(t^{d+1})\) at distance order \(t\). The two-face join is what realizes a nontrivial obstruction with only one extra vertex in every dimension.
