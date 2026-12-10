# Sharp cube-root stability in the all-low vertex-split chart

Fix the calibrated \(d\)-simplex ray menu (the \(d\) facet-to-apex normals, normalized moments \(1,2,3\)), in coordinates \(P=\operatorname{conv}(0,e_1,\ldots,e_d)\). Consider one-extra-vertex competitors with one vertex near each \(e_i\) and **two vertices near the all-low vertex \(0\)**, all these vertices extreme. In this chart the optimal local pointwise Hausdorff modulus is \(O(\delta^{1/3})\). The two-face clip joined to the other vertices gives sharpness. This is not asserted as a matching upper bound in the different chart where a measured high apex splits.

## 1. A common-apex variance test for the cubic

Write the competitor vertices as \(q_1,\ldots,q_d\) near \(e_i\), and \(q_0,w\) near zero. For coordinate \(i\), \(q_i\) is the unique high vertex. Let \(\alpha=(\alpha_0,\ldots,\alpha_d)\) be barycentric coordinates of \(w\) in \(S=\operatorname{conv}(q_0,\ldots,q_d)\), with \(\alpha_0\) near one. If \(\alpha_i\ge0\), use \(S\) as the anchor simplex; if \(\alpha_i<0\), instead use \(S'=\operatorname{conv}(w,q_1,\ldots,q_d)\) as the anchor. In the latter case the barycentric coordinates of the extra \(q_0\) at \(q_j\), \(j\ge1\), are \(-\alpha_j/\alpha_0\), so the \(i\)-th is positive. In both cases the convex hull triangulates as the chosen anchor plus the cones from the extra vertex to the visible facets, those with negative extra barycentric coordinate. Each has relative volume equal to the absolute value of that negative barycentric coordinate times anchor volume. Because facet \(i\) is not visible, every simplex in this decomposition contains the common high apex \(q_i\).

Put \(b_i=(q_i)_i\). The normalized \(i\)-projection \(X\) of \(Q\) thus obeys
\[
b_i-X\ \overset{\rm law}= U L,\qquad U\sim\operatorname{Beta}(d,1)
\]
independent of \(L\). Indeed choose a triangulation simplex with probability proportional to volume; its uniform barycentric mass off the common apex is \(U\), independent of its normalized base barycentrics, and \(L\) is the corresponding affine combination of base distances to \(b_i\). All those distances lie in a fixed small interval around 1 in this chart, since all non-apex vertices are near reference lows.

Write \(u_j=\mathbb E U^j=d/(d+j)\), normalize \(L\) to mean one without changing skewness, and put \(v=\operatorname{Var}L,\ t=\mathbb E(L-1)^3\) in those units. Then the variance and third centered moment of \(UL\) are
\[
V_0+u_2 v,\qquad C_0+3(u_3-u_1u_2)v+u_3t,
\]
with \(V_0=u_2-u_1^2>0\) and \(C_0<0\) for the \(\operatorname{Beta}(d,1)\) law. The reference positive skew of \(X=b_i-UL\) is \(-C_0/V_0^{3/2}\). Its deficit has a positive linear coefficient in \(v\), namely
\[
V_0^{-3/2}\left[3(u_3-u_1u_2)-\frac{3C_0u_2}{2V_0}\right]>0 .
\]
The \(t\) term is \(O(|t|)\le o(1)v\) in a sufficiently small chart, and the remaining Taylor terms are \(O(v^2)\). Thus the observed skew deficit \(O(\delta)\) gives \(\operatorname{Var}L=O(\delta)\) also in original units. Directly from the first two projection moments,
\[
\operatorname{Var}L=\frac{d+2}{d}\operatorname{Var}X-\frac{(b_i-\mathbb EX)^2}{d^2},\qquad
\mathbb EL=\frac{d+1}{d}(b_i-\mathbb EX).
\]
Since \(b_i-\mathbb EX\) stays positively near its reference value, \(b_i=1+O(\delta)\) and \(\mathbb EL=1+O(\delta)\). Hence \(\mathbb E(L-1)^2=O(\delta)\).

## 2. Translate the variance control to one-extra geometry

The anchor simplex in the decomposition has probability at least \(1/2\). Conditional on any triangulation simplex, \(L-1\) is a linear combination of the base vertex levels \(b_i-1-x_i\) under uniform base barycentrics, whose Gram matrix is positive definite with a dimension-only lower bound. Thus every anchor base vertex has its \(i\)-coordinate \(O(\sqrt\delta)\). In particular every \(q_j\), \(j\ge1\), is within \(O(\sqrt\delta)\) of \(e_j\) in full coordinates. The selected low tip (either \(q_0\) or \(w\)) is near zero in the \(i\)-coordinate.

Put \(P_+=\max_{j\ge1}(\alpha_j)_+\), \(P_-=\max_{j\ge1}(-\alpha_j)_+\), \(M=\max(P_+,P_-)\), \(m=\min(P_+,P_-)\). Both signs occur because both \(w\) and \(q_0\) are extreme: absent one sign, one would be contained in the other anchor simplex. The total exterior triangulation weight in each coordinate's choice is bounded below by \(c m\) (it is controlled by the negative sum of \(\alpha\), or by the positive sum divided by \(\alpha_0\) after swapping). Every exterior simplex's base contains the *other* tip. Its base Gram lower bound therefore gives
\[
\delta\ge c\,m\,|(\text{other tip})_i-(b_i-1)|^2.
\]
For the index maximizing \(|\alpha_i|=M\), that other tip's \(i\)-coordinate is at least \(c M-O(\sqrt\delta)\) by its affine barycentric identity in the anchor: the positive coefficient of \(q_i\) is \(\alpha_i\) or \(-\alpha_i/\alpha_0\), and all other anchor levels are \(O(\sqrt\delta)\). Thus either \(M=O(\sqrt\delta)\), or \(\delta\ge c m M^2\ge c m^3\).

In every coordinate the same identities give \((q_0)_i=(-\alpha_i)_+/\alpha_0+O(\sqrt\delta)\) and \(w_i=(\alpha_i)_++O(\sqrt\delta)\) (using \(b_i=1+O(\delta)\)). Therefore both tips are within \(O(\sqrt\delta)\) of the reference simplex: they are nearly nonnegative and their coordinate sums are bounded below 1 in the small chart. At least one tip is within \(O(m+\sqrt\delta)\) of zero. Together with the other matched vertices, this gives \(d_H(Q,P)=O(m+\sqrt\delta)=O(\delta^{1/3})\). The joined two-face corner-cut sequence in the companion note belongs to this chart and gives sharpness.
