# Two linear polynomial summaries suffice for an oriented regular triangle

Every fixed oriented regular triangle admits **two calibrated linear summaries** that identify the triangle globally among all positive-area triangles: one projected mean and one polynomial expectation. For a regular triangle one may choose the first coordinate parallel to a side, so its three projected levels are \(-a,0,a\). The same construction applies to any calibrated target triangle with three distinct centered projected levels whose product is zero. It is a mixed polynomial summary, not a two-actual-ray assertion. Combined with the one-summary impossibility it gives the unconditional sharp linear-summary count two for regular triangles, versus three for regular \(N\ge4\).

Translate the reference so its first coordinate mean is zero. Let \(U=(U_1,U_2,U_3)\) be uniform simplex barycentrics, and let \(a_i,b_i\) be a competitor's \(x,y\) vertex levels. The first summary fixes \(\sum_i a_i=0\). Write \(X=a\cdot U\), \(Y=b\cdot U\), \(S=\sum_i a_i^2\), \(P=\prod_i a_i\), and \(S_*\) for the reference value. Then
\[
\mathbb E X^2=S/12,\qquad \mathbb E X^4=S^2/60,\qquad
\mathbb E X^6=(S^3/8+P^2)/28.
\]
These follow from \(m_j=2h_j(a)/[(j+1)(j+2)]\) and the generating recurrence for homogeneous complete functions with \(e_1=0,e_2=-S/2,e_3=P\).

For \(f(x)=kx^2+\ell x+m\), project \(f(X)\) orthogonally in probability \(L^2\) to the span of the three barycentrics. Its regression coefficients are
\[
b_i^*(a)= k\bigl(2a_i^2/5-S/20\bigr)+\ell a_i+m.
\]
Indeed their Gram matrix is \(W=(\mathrm{Id}+\mathbf1\mathbf1^\top)/12\);
\(\mathbb E[U_iX^2]=(S/2+a_i^2)/30\) by differentiating the simplex homogeneous cubic identity. Thus the residual squared norm is \(3k^2S^2/400\), computed from \(\mathbb E X^4\) and the displayed coefficients. Choose \(k,\ell,m\) so \(b_i^*(a_*)=b_{*,i}\); this is just quadratic interpolation at the three distinct reference \(a_{*,i}\).

Measure the single additional expectation of
\[
H(x,y)=(y-f(x))^2-\frac9{20}k^2x^4+28x^6-\frac92 S_*^2x^2+\frac14S_*^3 .
\]
On any triangle obeying the first summary, the exact identity is
\[
\mathbb E_Q H
=(b-b^*)^\top W(b-b^*)+P^2+\frac{(S-S_*)^2(S+2S_*)}{8}\ge0.
\]
The quartic contraction cancels the regression residual; the remaining terms follow by the three simplex identities above. Equality gives \(S=S_*,P=0,b=b^*(a)\). Therefore the unordered \(x\) levels are the unique roots \(-\sqrt{S_*/2},0,\sqrt{S_*/2}\) of \(t^3-St/2-P\). At each level \(a_i\) the \(y\) coordinate is the corresponding calibrated regression value. The oriented triangle is exactly the reference. The standard SymPy replay verifies the complete identity by exact simplex integration.

This menu has global-small-residual pointwise \(O(\sqrt\delta)\) Hausdorff stability without an area floor. With noisy first mean, bounded aggregate expectation first bounds \(\mathbb E X^6\) and \(\mathbb E(Y-f(X))^2\), since the integrand is bounded below by \((Y-f(X))^2+14X^6-C\). It follows that \(\mathbb E Y^2\) is bounded, and the positive barycentric Gram matrix bounds all vertex coordinates. Recenter \(x\) by its measured mean, costing \(O(\delta)\) in the polynomial expectation on this bounded support. Now the sum of squares controls \(S-S_*,P,b-b^*\) by \(O(\sqrt\delta)\); simple reference roots give that same level error, and the regression formula gives it for paired \(y\) levels. Translating the reference up or down by \(t\) changes the aggregate by \(t^2\) without affecting the first row. Thus the exponent is sharp and there are nearby symmetric translation aliases for pairwise inversion.

For completeness, one arbitrary continuous expectation test can never identify a positive-area reference globally in this unrestricted triangle class. If the test is nonconstant on the reference, its average lies strictly between values at two interior points. Sufficiently small translated congruent triangles centered near those two points straddle the target value, and a continuous translation gives exact equality at the same smaller area. If the test is constant on the reference, a positive-area proper subtriangle matches it already. No centroid information is assumed in this lower argument.

## Every positive-area triangle admits the calibration

Choose the measured horizontal coordinate perpendicular to the vector from the given triangle's centroid to any one of its vertices. That vertex projects to zero about the centroid. The other two projections sum to zero, and neither can be zero since the triangle has positive area. Thus the centered levels are distinct and of the required form; the proof applies unchanged to this arbitrary fixed triangle. [The one-scalar obstruction](one-scalar-translate-obstruction.md) makes two minimal among arbitrary continuous expectation tests (the exhibited upper uses two polynomial expectations). The [independent check of the polynomial identity](verify-two-summary-triangle.py) is symbolic, not a full geometric Lean proof.
