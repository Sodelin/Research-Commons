# One extra vertex destroys the simplex two-summary inverse

Fix any full-dimensional oriented \(d\)-simplex \(P\), \(d\ge2\). Among simplices it has the companion optimal two-polynomial-summary inverse. But allowing just one extra extreme vertex makes **any two continuous expectation summaries insufficient**: a positive-volume matching non-simplex or other affine shape of strictly smaller volume exists with at most \(d+2\) vertices. Thus the two-summary achievement is genuinely tied to the strict simplex cap.

More generally, for each \(1\le m\le d\), \(m\) arbitrary continuous expectation tests fail to identify \(P\) among polytopes with at most
\[
d+1+\left\lfloor\frac{m^2}{4}\right\rfloor
\]
extreme vertices. For \(m=d\) this recovers sharpness of the cap-free \(d+1\) polynomial upper bound already within that finite polytope cap.

## Central half-polytopes with controlled complexity

Fix an interior point \(p\) of \(P\) and fix \(r=d-m\) of its vertices. Consider affine hyperplanes through \(p\) and those \(r\) vertices. The directions of this affine span have dimension \(r\): the \(r\) vertices alone have affine dimension \(r-1\), and the interior point is outside their affine hull. Thus the admissible oriented normals form a sphere \(S^{m-1}\) in the orthogonal complement.

For a chosen such hyperplane, let \(k,\ell\) be the numbers of remaining vertices strictly on its two sides. Both are positive because the hyperplane passes through an interior point and the simplex is full-dimensional. There are at most \(m+1\) remaining vertices, so \(k+\ell\le m+1\). There may be additional vertices on the hyperplane. Every new vertex of a half-polytope is the intersection with an edge crossing from a strict plus vertex to a strict minus vertex; there are at most \(k\ell\) such edges. Thus one half has at most
\[
(d+1)-\ell+k\ell=(d+1)+\ell(k-1)
\]
vertices, and the other at most \((d+1)+k(\ell-1)\). The extras are both at most \(\lfloor m^2/4\rfloor\), by the product bound for two nonnegative integers summing to at most \(m\). Each half has positive volume strictly below \(|P|\).

## Odd winding and contraction

Let \(F:\mathbb R^d\to\mathbb R^m\) be the vector of test integrands and \(M=\mathbb E_PF\). If some half has expectation \(M\), it is already a smaller-volume alias. Otherwise its normalized expectation difference gives a continuous map \(S^{m-1}\to S^{m-1}\). Complementary half expectations area-weight-average to \(M\), so the map is odd and hence has odd degree, not null-homotopic (for \(m=1\), it sends the two antipodes to opposite points, with the same immediate obstruction).

Shrink every half homothetically toward a fixed point \(z_0\) with \(F(z_0)\ne M\); if no such point exists, any different simplex is already an alias. All positive-size bodies remain admissible and have smaller volume. Unless some realizes \(M\), this defines a homotopy of the normalized direction maps, but for sufficiently small positive shrink factor every expectation is uniformly near \(F(z_0)\), so the resulting map lies in a short spherical cap and is null-homotopic. Contradiction. The alias occurs at a positive shrink size, not merely at a boundary degeneration.

In the key \(m=2\) case the normal circle consists of hyperplanes through the interior point and \(d-2\) fixed vertices. At most three simplex vertices can be off the cut, so one half can be a simplex and the other have one extra vertex, precisely the budget used here. This avoids any incorrect claim that both halves stay simplices.
