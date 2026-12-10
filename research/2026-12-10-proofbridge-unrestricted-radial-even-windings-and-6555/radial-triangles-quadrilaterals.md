# The unrestricted radial ratio for triangles and quadrilaterals

For positive-area convex \(Q\) with at most \(N\) vertices, \(N=3\) or \(N=4\), the centered scale-free polar ratio \(K=\mathbb E|Z-\mathbb EZ|^4/(\mathbb E|Z-\mathbb EZ|^2)^2\) is minimized uniquely by the regular \(N\)-gon up to similarity. This completes the unrestricted statement for every \(N\ge3\) together with the companion proofs for [pentagons](radial-pentagon.md) and [N≥6](radial-N6-plus.md). The quadrilateral certificate is an exact rational computation with an elementary sign proof, not a Lean formalization.

## Triangles

Every triangle is an invertible affine image of an equilateral one. Center and let \(M=L^\top L\succ0\) be the symmetric metric matrix of the affine linear part. The regular triangle's second and fourth tensors are rotationally invariant: the only angular harmonics in each even homogeneous degree are \(0,2\), or \(0,2,4\), and none of the nonzero harmonics is a multiple of three. If \(K_3=8/5\) is its ratio (by direct regular fan integration), the affine image has
\[
K=\frac{K_3}{2}\left(1+\frac{2\operatorname{tr}(M^2)}{(\operatorname{tr}M)^2}\right)\ge K_3,
\]
with equality iff \(M\) is scalar. This follows by angular integration or the isotropic tensor contraction, and is exactly the equilateral equality condition.

## Quadrilateral affine chart and probability moments

The diagonal intersection is interior. Using the two diagonal vectors as axes and scaling them separately, put the four cyclic vertices at
\[
(-(1-p),0),\ (0,-(1-q)),\ (1+p,0),\ (0,1+q),\qquad -1<p,q<1 .
\]
The affine metric in this chart is an arbitrary positive definite two-by-two matrix. Fan triangulation from the diagonal crossing expresses the uncentered probability moment of \(x^a y^b\) as
\[
\frac{a!b!}{2(a+b+2)!}
\big[(1+p)^{a+1}+(-1)^a(1-p)^{a+1}\big]
\big[(1+q)^{b+1}+(-1)^b(1-q)^{b+1}\big].
\]
Indeed the four triangular areas are products of the respective signed endpoint lengths divided by two, and their total area is two. Conditional uniform barycentric integration contributes \(2a!b!/(a+b+2)!\).

Center the coordinates and let \(W=(X^2,XY,Y^2)^\top\). For the pullback metric write \(v=(m_{11},2m_{12},m_{22})^\top\). Our desired inequality \(K\ge7/5\) says \(v^\top Bv\ge0\), for
\[
B=\mathbb E[WW^\top]-(7/5)(\mathbb EW)(\mathbb EW)^\top.
\]
The companion replay verifies the following exact leading minors, with \(P=p^2,Q=q^2\):
\[
B_{11}=(P+3)^2/324,\qquad
\det B_{[1,2],[1,2]}=
-\frac{(P+3)^2(5PQ-5P-5Q-3)}{87480},
\]
\[
\det B=\frac{(PQ-P-Q-15)
 \{5P^2(Q^2+Q-2)+5Q^2(P-2)+PQ-6P-6Q\}}{9841500}.
\]
Since \(P,Q\in[0,1)\), the first two minors are strictly positive. In the determinant the first factor is negative. The second factor is nonpositive term by term: \(Q^2+Q-2\le0\), \(P-2<0\), and \(PQ-6P-6Q<0\) unless \(P=Q=0\). Thus \(B\) is positive definite off \(P=Q=0\). At \(P=Q=0\) the first two minors are still positive and the determinant is zero, so \(B\) is positive semidefinite. The exact kernel is spanned by \((1,0,1)^\top\); thus equality means equal diagonal half-lengths after mapping and orthogonal diagonals, precisely a square. A triangle competitor has \(K\ge8/5>7/5\).

## Quantitative and sparse-data consequences

Normalize the positive metric to trace two (the ratio is scale-free). The displayed determinant is at least a positive constant times \(P+Q\) even on the closed parameter square \(0\le P,Q\le1\) by the last strictly negative term, and all matrix entries remain bounded. Hence the least eigenvalue is at least a constant times \(P+Q\) (divide the determinant by an upper bound on the product of the two larger eigenvalues). Since \(\|v\|\) is bounded below and the transformed normalized polar second moment on this metric slice is bounded above, \(K-7/5=O(\delta)\) forces \(p^2+q^2=O(\delta)\). The matrix entries change from their square values by \(O(p^2+q^2)\): their linear terms vanish by the two coordinate reflections \(p\mapsto-p,\ q\mapsto-q\), with their off-diagonal odd entries divisible by \(pq\). The spectral gap off the kernel of \(B\) at the square therefore gives \(v\) within \(O(\sqrt\delta)\) of its scalar-metric line. Affine half-diagonal and metric matching now gives \(O(\sqrt\delta)\) Hausdorff error to a square orbit after adjusting the measured centroid and normalized second moment. The triangle case has the analogous immediate estimate from its metric formula.

The centroid and polar second and fourth probability moments therefore identify the regular rotation orbit for \(N=3,4\) as well. These radial rows are sums of actual second and fourth directional moments at three equally spaced normals. For \(N=4\), the individual degree-four directional rows can have orientation information; only the summed radial row is asserted orientation-blind. Likewise, the two first coordinates fix translation. No independent phase claim beyond the prior degree-\(N\) formula is needed.

Here are the [exact centered quartic moment/PSD computations](verify-radial-quadrilaterals.py).
