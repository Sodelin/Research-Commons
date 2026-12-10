# Exact fold normal form and conditioning of raw sparse two-batch data

Use one fixed raw direction \(n\) through degree two and a nonparallel second raw direction \(x\) through \(K=2N-3\), as in the sparse calibration proof. Fix a strict \(N\)-gon with untied levels in \(x\), and retain a small strict cyclic chart with the same projected level ordering and upper/lower assignment. The raw two-batch map has an exact local fold along a simple covariance condition. This gives a sharp instability at the calibrated orthogonal angle, rather than a generic rank statement alone.

Let \(B\) consist of the full \(2N-2\) second-direction rows (area plus \(K\) positive-degree rows) and the first-direction mean (equivalently replace the raw first moment by the mean, since area is available and positive). The \(B\)-Jacobian has rank \(2N-1\): second-direction derivative kernel consists precisely of chordwise translation and shear, and the nonparallel first mean fixes one independent combination. Fix \(n=s x+t y\), \(t\ne0\); use normalized expectations just to express centered covariances of these raw-data shapes. Set
\[
r=\frac{\operatorname{Cov}(X,n)}{\operatorname{Var}(X)} .
\]
On the remaining shear \(y\mapsto y+\beta (x-\mathbb E X)\), \(r\) changes linearly by \(t\beta\). Therefore \((B,r)\) is a smooth local coordinate chart by the inverse function theorem. The \(B\)-fibers are exactly these local shears: they contain the shear segment and the local \(B\)-level set is one-dimensional, with \(r\) parameterizing the shear.

Replacing the final raw second moment by centered variance is another smooth local target coordinate change. In the chart the complete two-batch map is exactly
\[
(B,r)\longmapsto\big(B,\ V_\perp(B)+\sigma_X^2(B)\,r^2\big),\quad
\sigma_X^2=\operatorname{Var}(X)>0.
\]
Indeed \(V_\perp=\operatorname{Var}(n-rX)\) is invariant along the fixed-\(B\) shear, and \(\operatorname{Var}(n)=V_\perp+r^2\operatorname{Var}(X)\). Both are smooth in \(B\) by a local chart section with fixed \(r\).

**At \(r=0\).** The reference-only inverse has sharp Hölder exponent \(1/2\): bounded transverse derivatives control \(B\), and the last residual controls \(r^2\) after subtracting the \(B\)-variation. Inverse chart bounds give the Hausdorff estimate; the exact shear with fixed \(B\) has discrepancy quadratic in \(r\) and first-order Hausdorff displacement. Pairwise local injectivity fails since \((B,r)\) and \((B,-r)\) are aliased.

**At \(r_0\ne0\) near the fold.** In a small chart neighborhood with \(|r-r_0|\le|r_0|/2\), the two-batch map is pairwise locally Lipschitz invertible with conditioning \(O(|r_0|^{-1})\) by the exact difference of squares, plus bounded smooth \(B\)-derivatives. The matching lower order follows by differentiating the shear at fixed \(B\) (last derivative \(2\sigma_X^2 r_0\), shear has nonzero normal displacement at an exposed vertex). The exact competing shear \(r=-r_0\) is at Hausdorff distance \(\Theta(|r_0|)\), so no ball centered at the reference extending past this alias is injective. Locally uniform chart bounds also provide an injective ball of radius a fixed positive multiple of \(|r_0|\). The equivalence of vertex and Hausdorff distances on a small strict chart follows by using two independent fixed exposing normals per reference vertex, which keep exposing their matched competitor vertices.

If the calibrated second normal varies smoothly through a covariance-orthogonal direction at a fixed \(P\), assume the projected levels are untied there. They remain untied nearby and the above charts and constants are uniform for the normal parameter in a small interval, by smooth moment dependence and uniform inverse bounds at the fold. Here \(r_0=\operatorname{Cov}(X,n)/\operatorname{Var}(X)\) has a simple zero in the normal angle (the covariance matrix is positive definite and \(n\) is fixed nonzero), so the sharp inverse conditioning and maximal injective radius scale respectively as inverse angular distance to the fold and angular distance to it. This is finer than the discrete necessity-of-a-final-scalar result; it concerns the raw two-batch subdesign and does not assert a normalized general fold away from regular examples.

Analytic proof, not Lean-compiled.
