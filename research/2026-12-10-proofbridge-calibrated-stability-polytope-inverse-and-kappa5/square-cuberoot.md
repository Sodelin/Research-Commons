# Sharp cubic-root noisy stability for the calibrated square's two sparse rays

Let \(P=[-1,1]^2\). In the two orthogonal side-normal directions measure normalized uniform-body moments of degrees \(1,2,4\). For every fixed positive competitor area floor, the Hausdorff error to \(P\) is \(O(\delta^{1/3})\) for all positive-area convex competitors whose six-row residual is sufficiently small. The same estimate is local at \(P\) without explicitly stating an area floor. This exponent is sharp even among polygons with at most **five** vertices and area bounded below. The earlier exact uniqueness among all positive-area convex bodies has no global noisy modulus without an area floor (diagonal strips). No sharpness for a strict four-vertex cap is asserted.

## 1. From the six rows to width and curvature information

All constants may depend on the fixed reference and area floor. The means and variances uniformly bound supports by the marginal tent width estimate; hence the difference between raw and centered fourth moments is \(O(\delta)\) while the variance stays away from zero. The measured standardized fourth moments are \(9/5+O(\delta)\).

Map each actual support interval affinely to \([-1,1]\). For the concave probability density there let \(Z\) be its triangular-tent mode and \(m=\mathbb EZ,z=\mathbb EZ^2\). The exact companion identity is
\[
M_4-\frac95 V^2=\frac{(1-z)^2}{60}+\frac{m^2(2-z)}{45}+\frac{m^4}{135}
+\frac{\operatorname{Var}(Z^2-mZ)}{15}.
\]
Since \(V\) is bounded in these interval units, it gives
\[
|m|+|1-z|=O(\sqrt\delta),\qquad
\mathbb E(1-Z^2)^2=O(\delta)
\]
(the latter by bounding \(\operatorname{Var}(Z^2)\) using \(\operatorname{Var}(Z^2-mZ)\) and \(m^2\operatorname{Var}Z\)). Its actual mean in interval units is \(m/3\), actual variance there is \((1+z)/6-m^2/9\). Comparing to the measured means and variances shows that the original bounding box endpoints differ from those of \(P\) by \(O(\sqrt\delta)\). Independently map the two axes to make the competitor's bounding box exactly \([-1,1]^2\) from now on. This loses only \(O(\sqrt\delta)\) Hausdorff error.

Set \(\epsilon=\delta^{1/3}\) and \(d=1-\epsilon\). For either marginal,
\[
f(t)=\frac12+O(\epsilon)\qquad (|t|\le d).
\]
Here the tent with mode \(q\) on \([-1,1]\) is \(T_q(t)=(1+t)/(1+q)\) for \(t\le q\), and \(T_q(t)=(1-t)/(1-q)\) for \(t\ge q\), with one-sided endpoint interpretations. Compare to the endpoint mixture \(L_q(t)=(1+qt)/2\). If \(q\ge0,t\le q\), then both \(T_q\) and \(L_q\) differ from \(T_1\) by \(O(1-q)\); the symmetric statement holds for \(q\le0,t\ge q\). In each exceptional case \(1-|q|\ge\epsilon\), so its mode probability is \(O(\delta/\epsilon^2)=O(\epsilon)\). Average these bounds and use \(\mathbb E L_Z(t)=(1+mt)/2\).

Let \(A\) be the competitor area in bounding-box coordinates and \(w\) either of its chord widths. Distributionally on \((-1,1)\), a tent contributes a negative slope jump \(2/(1-q^2)\) at its mode \(q\); thus
\[
\int_{-1}^1(1-t^2)^3\,d(-w'')(t)
=2A\,\mathbb E (1-Z^2)^2=O(\delta).
\]
Endpoint modes contribute zero. The identity holds for arbitrary concave densities by their positive tent representation (or by the distributional nonnegative second derivative measure); piecewise-affine approximation has the same limit. Each of the two slice endpoint graphs has its curvature measure bounded by \(-w''\) (upper endpoint concave, lower endpoint convex). This applies in both axes.

## 2. Four edge tangents and aspect recovery

A compactness reduction allows assuming the competitor is within any fixed small distance of the square: otherwise an area-floor sequence with residual tending to zero would have a positive-area Hausdorff limit with exact rows, contrary to the companion uniqueness. In the local theorem this closeness is assumed. In particular the endpoint graphs have tangent slopes at zero of arbitrarily small absolute value (compare values at \(0,\pm1/2\)), and their central intercepts are close to the respective signed unit values. The area is bounded away from zero.

For the four slice endpoint graphs, take supporting affine tangents at zero, including any support slope between the one-sided derivatives. Concavity/convexity puts \(Q\) inside their intersection \(D\). Each tangent and its endpoint graph differ by \(O(\epsilon)\) on \([-d,d]\). For example for an upper graph on \(0\le x\le d\), the gap is at most \(\int_{[0,x]}(x-t)\,d(-U'')(t)\), counting any atom at zero. Since \(x-t\le1-t\) and \(1-t\ge\epsilon\), this is at most a constant times \(\epsilon^{-2}\int(1-t^2)^3d(-U'')=O(\epsilon)\). The other signs and graphs are identical with the axis reversed or graph negated.

Use notation for the four tangents
\[
u+s x,\qquad l+s_-x,\qquad r+t y,\qquad q+t_-y .
\]
The first two bound \(y\) above/below, the last two bound \(x\) above/below. Because \(w(x)=A/2+O(\epsilon)\) and the tangent gaps are \(O(\epsilon)\) on \([-d,d]\), evaluating both widths at \(\pm d\) gives
\[
u-l=A/2+O(\epsilon),\quad r-q=A/2+O(\epsilon),\quad
s_--s=O(\epsilon),\quad t_--t=O(\epsilon).
\]
The actual extreme values \(y=\pm1\) are attained in \(Q\), so containment in the tangents gives \(u+|s|\ge1\) and \(l-|s_-|\le-1\). Conversely evaluate the tangent/endpoint comparison at \(x=\pm d\) and use the bounding box to obtain \(u+d|s|\le1+O(\epsilon)\), \(l-d|s_-|\ge-1-O(\epsilon)\). Therefore
\[
A/2+2|s|=2+O(\epsilon),\qquad A/2+2|t|=2+O(\epsilon).
\]

We also have \(A(D)=A+O(\epsilon)\). To see this, all four tangents exceed their associated square bounds by at most \(O(\epsilon)\) on the full interval \([-1,1]\) (extend \([-d,d]\) by the bounded slopes). Thus any point in \(D\) obeys
\[
(|x|-1)_+\le C\epsilon+\tau_x(|y|-1)_+,\qquad
(|y|-1)_+\le C\epsilon+\tau_y(|x|-1)_+,
\]
with small \(\tau_x,\tau_y\), the largest side and top/bottom slope magnitudes respectively. Solving puts \(D\) within the \(O(\epsilon)\) enlargement of the box. On the strip \(|x|\le d\), its vertical slice extends past that of \(Q\) by at most the sum of its two tangent/graph errors, \(O(\epsilon)\). Outside this strip its area is \(O(\epsilon)\) by the box bound. This proves the area comparison.

Replace \(s_-\) by \(s\) and \(t_-\) by \(t\) to make a parallelogram with inequalities \(l\le y-sx\le u,\ q\le x-ty\le r\). Its area differs from that of \(D\) by \(O(\epsilon)\): on the uniformly bounded boxes the adjusted constraints change by only \(O(\epsilon)\), and expanding/shrinking both intervals in the uniformly invertible coordinate map \((x,y)\mapsto(x-ty,y-sx)\) sandwiches the discrepancy. Hence
\[
A=\frac{(u-l)(r-q)}{1-st}+O(\epsilon),\qquad A/4=1-st+O(\epsilon).
\]
Combine with the support identities to get \(|s|=st+O(\epsilon)\), \(|t|=st+O(\epsilon)\). Since the slopes were already small, both are \(O(\epsilon)\), and \(A=4+O(\epsilon)\). The intercepts are therefore within \(O(\epsilon)\) of their signed unit values, by the individual extreme inequalities. On \(|x|\le d\), the actual top/bottom are \(1+O(\epsilon)\) and \(-1+O(\epsilon)\); the competitor therefore contains an \(O(\epsilon)\)-inset rectangle and is contained in the reference box. This proves Hausdorff \(O(\epsilon)\). Undoing the \(O(\sqrt\delta)\) normalization gives the reported \(O(\delta^{1/3})\).

## 3. Sharp lower sequence

Cut off one square corner by a right isosceles triangle with leg length \(h\). The result is a strict pentagon at Hausdorff distance \(h/\sqrt2\) from the square. Translate and diagonally rescale it so both means and variances are exactly the reference values; these operations are \(O(h^2)\) because the removed area is \(h^2/2\). The Hausdorff distance remains of order \(h\).

In the corresponding marginal the derivative of the normalized fourth-minus-\((9/5)\) times variance-squared at the uniform interval is tested by
\[
g(x)=x^4-\frac65x^2+\frac15.
\]
Indeed centering contributes no first-order fourth change because the reference third moment is zero, and probability normalization yields the constant. This polynomial vanishes at the clipped endpoint \(x=1\) (or at \(-1\) for the other corner). On the deleted triangle it is \(O(h)\); its first-order effect is \(O(h^3)\), and the Taylor remainder in removed area is \(O(h^4)\). Both standardized fourth deficits are therefore \(O(h^3)\), unchanged by the affine recenter/rescale. This gives the optimal cubic-root obstruction even with a nonvanishing area and five vertices. It does not preclude a better exponent for an at-most-four competitor cap.
