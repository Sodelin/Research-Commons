# The proper capped all-low vertex exponent is sharp as well

Fix a proper calibrated simplex block with \(2\le m<d\), and let \(k=d-m\) be its kernel dimension. For polytopes with at most \(N\ge d+1\) vertices define
\[
r=\min\!\left(m,\left\lfloor\frac{N-m}{k+1}\right\rfloor\right).
\]
The origin-only bound \(O(\delta^{1/(r+1)})\) of the proper capped theorem is sharp, **even when all \(d\) high supports are exactly one**. No volume floor. This concerns the all-low vertex, not the full Hausdorff error, which on proper capped branches is usually dominated by a high vertex. The single-block directed case is excluded.

The upper is the exposing-window argument in the prior proper capped proof. Here is a matching low-face family with exactly the cap scaling dictated by the \(k+1\) vertices of the whitened base.

## Lower when \(r\ge2\)

In the source ordinary simplex write \(R\) for the set of \(m\) representative indices, choose a subset \(I\subset R\) of size \(r\), and set
\[
U=\sum_{i\in I}x_i,\qquad W=\sum_{j\in R\setminus I}x_j .
\]
Retain the region
\[
U/t+W\ge1
\]
for small \(t>0\). At every source all-low vertex (the origin and the \(k\) discarded-coordinate vertices) the cutting functional is zero. At each nonselected representative high vertex it is exactly one, and at each selected high vertex it is \(1/t>1\). Thus all \(m\) high vertices survive, all \(k+1\) base vertices are removed, and each of the \(r(k+1)\) edges from a removed vertex to a selected high acquires one genuine new intersection vertex. Edges to a nonselected high meet it at its already retained endpoint. A one-halfspace cut of a simplex has only retained vertices and edge intersections: a vertex on the cut has an active simplex face of dimension at most one unless it was already a vertex. Therefore the total cap is
\[
m+r(k+1)\le N .
\]
On the retained body \(U+W\ge t+(1-t)W\ge t\).

For the source normalized uniform measure, conditional on the individual nonselected representative coordinates, the remaining barycentric coordinates scaled by \(1-W\) are uniform simplex coordinates, independently of those conditioning values. This is the elementary Dirichlet simplex disintegration (or use the affine fiber scaling). The removed event is exactly
\[
U/(1-W)<t .
\]
The ratio is independent of those conditioning values and has law \(\operatorname{Beta}(r,k+1)\), since the remaining barycentric coordinates consist of the \(r\) selected visible coordinates and the \(k+1\) low/base coordinates including the zero vertex. Thus the removed mass \(A\) is \(\Theta(t^r)\). Every unselected representative marginal remains **exactly** the original marginal after the cut. For a selected coordinate its value in the removed region lies in \([0,t]\), and its conditional mean is \(\Theta(t)\): the scaled sum of \(r\) selected coordinates, conditioned to be below \(t\), has mean \(\asymp t\); the individual mean is \(1/r\) of that, and the independent factor \(1-W\) has fixed positive mean.

Push the body through the usual full-rank near-copy map, retaining representatives and assigning each nonrepresentative row \(x_{r(j)}+s x_j\) with \(s=o(t^{r+1})\). This is invertible (subtract representative rows) and every row still reaches high value one at its block representative source vertex, with no larger value anywhere. For all rows of a selected block, apply the affine rescaling about one by \(1+A/d\); do not rescale unselected blocks. This keeps every high exactly one.

If \(M_j\) denotes the calibrated cone raw moment of degree \(j\), removal of the low mass in a selected row changes it by
\[
A M_j-A\mathbb E_{\rm del}X^j+O(A^2).
\]
The first-order effect of scaling about the apex cancels \(A M_j\) because \(j(M_j-M_{j-1})=-dM_j\); this identity follows immediately from \(M_j/M_{j-1}=j/(d+j)\). The remaining selected-row residual is \(O(t^{r+1})\) and has that exact order at \(j=1\), since \(A\mathbb E_{\rm del}X=\Theta(t^{r+1})\) and \(A^2=o(t^{r+1})\). The negligible rank perturbation costs smaller order and unselected representatives were unchanged. Thus \(\delta=\Theta(t^{r+1})\). Since the representative sum shifts by \(O(A)=o(t)\) in the apex rescaling, the origin is still a distance \(\gtrsim t\) away. The bodies approach the chosen block and have positive volume. This is the matching \(1/(r+1)\) lower.

## Lower when \(r=1\)

Use a source affine simplex itself. At each high representative vertex assign its own representative height one; assign its other representative coordinates \(-s(k+1)/(m-1)\). At every low/base source vertex assign every representative coordinate \(+s\). Thus each representative row has a unique high value one and its \(d\) low values sum exactly to zero. It follows by the uniform simplex barycentric moment formula that the first variation of every measured moment vanishes; the second moment changes by a positive constant times \(s^2\). Each high is still exact and the representative sum is at least \(m s\) at every vertex for small \(s\) (at a high vertex it is \(1-(k+1)s\)). The origin gap is \(\gtrsim s\).

Make nonrepresentative rows copied representatives plus \(s^3 x_j\) to fill rank, preserving the high value one at each corresponding representative source vertex. After subtracting representative rows the ordinary nonrepresentative variables have diagonal coefficient \(s^3>0\); the representative block tends to the identity, so this affine map is invertible. Residual remains \(\Theta(s^2)\), and the resulting simplex lies within every allowed cap. This supplies the matching low-origin square-root lower for \(r=1\).
