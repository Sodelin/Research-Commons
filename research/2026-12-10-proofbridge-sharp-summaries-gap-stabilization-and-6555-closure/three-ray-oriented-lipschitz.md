# Three calibrated normalized directions: exact orientation and global-small-residual Lipschitz

For every fixed regular \(N\)-gon \(P\), \(N\ge3\), there is a calibrated choice of three distinct actual projection normals such that probability-normalized moments through degree \(2N-3\) in the three directions identify **the oriented polygon itself** among all positive-area convex polygons with at most \(N\) extreme vertices. Moreover there is a global-small-residual pointwise Lipschitz estimate to \(P\), with no competitor area floor, and local pairwise Lipschitz at \(P\). For \(N\ge5\) three is the sharp direction count by the companion two-ray affine obstruction. This is not a claim that the degree bound or number of moment rows is sharp.

## Directional finite determination in the capped polygon class

Fix a unit normal and let \(f(t)\) be the normalized chord profile, extended by zero. On its support this is continuous, concave, piecewise affine, with knots among the projected vertex coordinates. Allow a jump in value at either support endpoint (exactly when that support has an edge). Distributionally \(f''\) is a linear combination of point masses at projected knots and first derivatives of point masses at the nonzero value jumps. Define, off the real support,
\[
F(z)=\int\frac{f(t)}{(z-t)^3}\,dt
     =\tfrac12\langle f'',(z-t)^{-1}\rangle .
\]
The equality is integration by parts twice. The function is rational with denominator degree at most \(N\): charge each distinct pole location one projected vertex, and each endpoint double pole one extra vertex on that support edge. Thus \(F=A/B\) with \(\deg B\le N\), \(\deg A\le\deg B-3\), and Laurent expansion
\[
F(z)=\sum_{k\ge0}\binom{k+2}{2}m_k z^{-k-3}.
\]
For two such profiles the difference denominator has degree at most \(2N\). Matching \(m_0,\ldots,m_{2N-3}\) makes the difference \(O(z^{-2N-1})\), which forces the numerator zero. Then all moments agree, and compact support gives equality of probability laws. Here \(m_0=1\) costs no measurement.

## Calibration and global uniqueness

Choose the first two distinct normals to have no projected vertex ties on \(P\), and to have different absolute centered directional \(N\)-th moments there. Such choices exist: the pure degree-\(N\) phase of the centered regular polygon is
\[
m_N(n_\alpha)=\frac{2^{2-N}R^N}{(N+1)(N+2)}\cos N(\theta-\alpha)
\quad\text{if \(N\) is odd},
\]
and if \(N\) is even the same nonzero cosine term is added to an angularly constant positive term. This follows by fan triangulation of the pure complex moment and binomial expansion; the actual coefficient is nonzero, so the absolute value is not constant on any open interval. For the even formula the constant term is the \(j=N/2\) contribution. Choose the first two normals avoiding finitely many projection ties and the finite absolute-moment equalities for the second normal.

With exact data in those first two directions any competitor has the same two profiles by the preceding lemma. Each untied reference law has \(N\) distinct nonzero slope-change knots: the interior ones from strict corners and the endpoints from nonparallel adjacent edges. Therefore the competitor has \(N\) vertices and one vertex at each projected level in each view. In the invertible two-normal coordinate map the candidate set is a finite subset of the at most \(N!\) pairings of the two ordered level lists.

For each distinct candidate, there is a supporting direction with different support value from \(P\), hence a differing normalized chord law and a differing moment of some degree at most \(2N-3\). That degree's directional moment difference is a nonzero homogeneous polynomial in the normal coordinates. Its projective zero set is finite. Choose the third normal outside the union of these finite bad sets and the first two lines. This choice excludes every other oriented candidate.

## Differential and compactness stability

In either first view the projection levels stay distinct on a vertex chart near \(P\). Write \(F=\sum_i a_i(z-t_i)^{-1}\), with nonzero weights \(a_i\) from slope jumps and smoothly varying \(t_i,a_i\). A derivative \(DF\) in any vertex tangent has poles of order at most two, with leading double-pole coefficient \(a_i\,Dt_i\), hence a denominator of degree at most \(2N\). If the directional data derivative through degree \(2N-3\) vanishes, \(DF=O(z^{-2N-1})\), hence \(DF=0\) and each \(Dt_i=0\). Applying this in the two independent normals forces all vertex velocities zero. Choose \(2N\) independent data rows and apply the inverse function theorem in the labeled chart. The matching of labels to a Hausdorff-near \(N\)-gon is unambiguous: every disjoint small neighborhood of an exposed reference vertex contains some competitor vertex, hence exactly one. Thus there is a local pairwise Lipschitz inverse in that chart.

Finally bounded first and second moments in the first two directions uniformly bound vertices, via the fixed-endpoint tent width estimate \(\mathrm{width}\le\sqrt{24}\sigma\). If data residuals tended to zero for a sequence staying away from \(P\), take a Hausdorff subsequence by converging vertex lists. For a positive-area limit normalized moments are continuous, contradicting exact orientation uniqueness. If its area is zero, take a further weak limit of the normalized uniform probability measures; it is supported on the limiting line or point. The means and equal nonzero variances in the first two unit normals then imply that centered projected coordinates along that line obey \(Y=\pm X\) almost surely (a point is impossible). This contradicts the deliberately unequal absolute \(N\)-th moments, which are measured since \(N\le2N-3\) for \(N\ge3\). Therefore all sufficiently small residual competitors are in the local chart. This gives the stated global-small-residual pointwise Lipschitz estimate even without an area floor.

## Equally spaced alternative

For \(N\ge5\), the [sparse radial menu with three equally spaced normals](https://github.com/Sodelin/Research-Commons/blob/1bc0685494b4ad2e9db8f6f23436a3cbbe60127d/research/2026-12-10-proofbridge-unrestricted-radial-even-windings-and-6555/README.md) needs only degrees 1,2,4 for the rotation orbit and can identify the oriented reference by adding degree-\(N\) rows in those same directions. If \(3\nmid N\), two independent phase evaluations are available. If \(3\mid N\), calibrate one of the three normals along a reference vertex axis; then the degree-\(N\) cosine takes an extreme value, which determines the exact orientation modulo \(2\pi/N\) at that reference. The latter phase reconstruction is only pointwise square-root and cannot be pairwise injective near the reference inside the rotation orbit: the two opposite small rotations are mirror images and give identical complete profiles in the fixed three equally spaced normals. The general three-direction construction above avoids this degeneracy.
