# Exactly what two even-moment rays say about regular triangles and squares

Consider uniform probability measure on a positive-area convex polygon and two distinct projection-normal lines. The data are the two marginal means and their centered second and fourth moments, equivalently the normalized moments of orders 1, 2 and 4 when the common reference centroid is the coordinate origin. There is no area or cubic measurement. The statements below concern identifying a regular reference among competitors with at most the same vertex count.

This convention matters: if only *raw* first, second and fourth moments are reported about a different origin, one cannot generally recenter the fourth algebraically without the third. The counterexamples with identical full profiles below are invariant under simultaneous translations; the other examples and the uniqueness result use the centered convention just stated.

## Triangles: two normals never certify the regular orbit

Fix a triangle and subtract its centroid. In a normal direction let its vertex values be \(\ell_1,\ell_2,\ell_3\) with \(\sum\ell_i=0\). Let \(h_j\) be their complete homogeneous symmetric polynomials. The uniform triangle is the barycentric average with Dirichlet \((1,1,1)\) coefficients; simplex integration gives \(\mathbb E X^j=2h_j/((j+1)(j+2))\). Since \(h_1=0\), the degree-four recurrence gives \(h_4=h_2^2\). Hence in every direction
\[
\mathbb E X^4=\frac{12}{5}(\mathbb E X^2)^2.
\]
So the fourth adds nothing for triangles. For any two distinct unit normals \(u,v\), start from the equilateral variance \(\sigma^2\), and choose nonzero symmetric \(A\) with \(u^\top A u=v^\top A v=0\). Such \(A\) exists because there are two homogeneous equations on the three-dimensional symmetric matrix space, and it cannot be scalar. For sufficiently small nonzero \(\varepsilon\), \(\Sigma=\sigma^2\mathrm{Id}+\varepsilon A\) is positive definite. Apply \(\Sigma^{1/2}/\sigma\) to a centered equilateral triangle. This gives a nonregular triangle with matching data for those normals, arbitrarily close to the regular triangle. Also, among equilateral triangles themselves the means and the second/fourth centered moments are angle-independent, so the data do not determine orientation even conditional on regularity.

## Squares: complete two-normal classification for a regular reference

**Nonorthogonal normals.** Fix the map \(Lz=(u\cdot z,v\cdot z)\), and put \(A=L^{-1}\operatorname{diag}(1,-1)L\). This invertible involution is not orthogonal: an orthogonal map would preserve \(u\cdot v\), whereas \(A^\top u=u,\ A^\top v=-v\). It cannot be a similarity either because its determinant has absolute value one. Therefore the image under \(A\) of any centered square is a nonsquare parallelogram. Both entire marginal laws match, since the first stays unchanged and the second is reflected and each marginal is symmetric.

**Orthogonal normals, neither parallel to square sides nor along diagonals.** Choose the normals as \(x,y\), rotate or relabel the square generators as \((c,s),(-s,c)\), with \(0<s<c\) and \(c^2+s^2=1\) after rescaling. Replace the generators by \((c,c),(s,-s)\). They form a nonsquare rectangle. For independent \(U,V\) uniform on \([-1,1]\), either marginal of each uniform parallelogram is \(aU+bV\) with the same unordered pair of absolute coefficients \(\{c,s\}\), so both full laws match. One rational choice is \(c=4/5,\ s=3/5\).

**Orthogonal normals along diagonals.** Scaling the reference to the diamond with vertices \((\pm1,0),(0,\pm1)\), its two marginals have single symmetric tent densities, variance \(1/6\), and centered fourth \(1/15\). Instead, set \(d=\sqrt{3/7}\), use the strict convex quadrilateral with vertices
\[
(2d,0),\ (0,2d),\ (-d,0),\ (0,-d),
\]
and translate by its centroid. The diagonals do not bisect one another, so it is not a square. Each uncentered marginal is a tent of support \([-d,2d]\) and peak at zero. A tent density with endpoints \(a,b\) and peak \(t\) is the barycentric distribution with knots \(a,t,b\); even when a peak is at an endpoint it is obtained by a limiting or repeated-knot simplex integral. Thus its centered moments satisfy the triangle identity above, and its variance here is \((d^2+2d^2+4d^2)/18=1/6\). Both marginals match the diamond in orders 1, 2 and 4, though not in full.

**Orthogonal normals parallel to square sides.** In this case the data determine the square exactly. The regular marginal has fourth-to-variance-squared ratio \(9/5\), and the equality condition in the next paragraph forces either marginal of any competitor to be genuinely uniform. If the \(x\)-marginal is uniform, then the vertical chord endpoint functions have a constant difference throughout the interior of the projection interval, by continuity of a concave chord length. The lower function is convex and the upper concave, so both are affine, giving a parallelogram with vertical sides. Uniformity of the \(y\)-marginal gives horizontal sides in the same way. Equal projected variances make the resulting rectangle a square of the reference scale, and its centroid determines its position.

## An exact one-dimensional concavity identity

Affinely map the support of a concave marginal probability density to \([-1,1]\). For polygon marginals the density is piecewise linear. It is a probability mixture of unit-area tent densities with fixed endpoints and random peak \(T\in[-1,1]\). Indeed the endpoint interpolation is a nonnegative combination of the two endpoint tents, and each negative jump of slope of the remaining zero-endpoint function contributes a positive multiple of the interior tent there. The total integral normalizes these coefficients. Write \(m=\mathbb ET,\ B=\mathbb ET^2,\ C=\mathbb ET^3,\ D=\mathbb ET^4\). The same simplex integration for \((-1,T,1)\) gives the four raw moments
\[
\frac m3,\quad \frac{1+B}{6},\quad\frac{m+C}{10},\quad\frac{1+B+D}{15}.
\]
Writing \(V\) for the variance and \(M_4\) for the centered fourth, direct expansion yields
\[
540\left(M_4-\frac95V^2\right)
=9(1-B)^2+36\operatorname{Var}(T^2-mT)+4m^2(6-3B+m^2).
\]
Every term is nonnegative because \(B\le1\), and equality forces \(B=1,m=0\). Thus the mixing measure is equally supported at the two endpoints and the marginal is uniform. For comparison, the upper endpoint also has an identity:
\[
15\left(\frac{12}{5}V^2-M_4\right)
=\operatorname{Var}(T)^2+\mathbb E[(T-m)^2(1-T^2)]\ge0,
\]
with equality exactly for a deterministic peak, i.e. a single tent. These identities refer to probability-normalized moments and are invariant under the initial affine rescaling of the support.

## Independent orientation distinction

Within the already-known square orbit, the fourth projected probability moment is
\[
L^4\left(\frac7{30}-\frac1{30}\cos(4(\theta-\alpha))\right)
\]
for generators of length \(L\) and one generator at angle \(\alpha\). The scale \(L\) is already determined by the variance. Two fixed normal angles give independent phase rows exactly if \(\sin(4(\theta_2-\theta_1))\ne0\). If that determinant is zero, a particular measured phase at an extremum is still unique modulo the physical quarter-turn symmetry; otherwise it admits two phases. This is not a regular-orbit test: nonorthogonal normals can supply independent phase rows yet always have the oblique nonsquare alias above; diagonal-aligned orthogonal normals have a scalar phase extremum yet also admit the strict-quadrilateral alias.

These claims address triangles and quadrilaterals only. They do not assert that two rays are universally sufficient at larger vertex counts, or that phase inversion away from its extrema is a shape-stability estimate.