# Equispaced axial menus versus interpolation at regular polygon references

## Scope and results

All normal directions below are distinct as projective rays; a menu measures the probability-normalized moments of orders \(0,1,2,3,4\) in each chosen direction. The reference \(P\) is a centered regular \(N\)-gon and competing shapes are positive-area convex polygons with at most \(N\) extreme vertices. Rotation is about the measured center; area is unmeasured.

* For every \(N\ge5\), **four equally spaced projective normals** already identify \(P\) globally up to rotation. Order four is sharp for this design because the scaled-square alias matches the complete moments through degree three. This does not show that four rays are the global minimum.
* For \(N\ge7\), among menus of at most three rays, exactly the equally spaced three-ray menus identify the orbit **locally** at \(P\). Every other such menu has exact nearby off-orbit aliases. This local proof does not itself control the global three-ray fiber; the [separate cap theorem](three-ray-global-N6-plus.md) supplies global recovery for the equispaced design when N≥6.
* For \(N\ge7\), four rays have derivative rank 12 or 13, with an exact algebraic criterion below. Rank 12 in this case guarantees global orbit identification; rank 13 leaves exact local off-orbit aliases whenever \(N\ge8\). At \(N=7\), rank 13 means local orbit identification and does not settle the global fiber.
* Five distinct normals are necessary and sufficient for unrestricted *linear interpolation* of all complete quartic moments, not necessary for identifying a regular reference. Five guarantee global orbit recovery on every distinct menu for \(N\ge5\), by the [complete degree-four theorem](https://github.com/Sodelin/Research-Commons/blob/a1b6c0583a8c51be1ee206f78a97188c71af123b/research/2026-12-10-proofbridge-sharp-degree-four-a10-and-weighted-6655/sharp-normalized-degree-four.md). Four are not a universal replacement when \(N\ge8\).

## 1. A lower support bound needs only moments through three

A centered one-dimensional concave marginal of variance \(\sigma^2>0\) and zero third moment agrees through degree three with the uniform law on \([-\sqrt3\sigma,\sqrt3\sigma]\). Compare the two densities by subtracting the uniform from the concave marginal. On the common support interval the concave marginal exceeds the constant on at most one interval. Each tail past the uniform support is positive and can add at most one positive sign block. If \(k\) is the number of such tails, at most \(1+k\) positive blocks occur and \(k\) extremal signs are positive, giving at most \(2+k\) sign changes. The two supports have open overlap since both means are zero and each variance is nonzero. Endpoints and zero segments are understood almost everywhere; the count uses no continuity across support endpoints.

A nonzero difference with at most three sign changes has a sign-matching polynomial of degree at most three with nonzero integrated product. The four matched moments exclude this. Thus either both marginals coincide or there are two tails; in either case the distances of both supporting lines are at least \(\sqrt3\sigma\). Applied to each direction of a convex polygon \(Q\) with vanishing centered cubic tensor and covariance matrix \(\Sigma\), this gives squared centered inradius at least \(3\lambda_{\min}(\Sigma)\).

Write \(\mu_2=\mathbb E_Q|z|^2\) in centered coordinates and \(K_N\) for the regular \(N\)-gon radial ratio \(\mathbb E|z|^4/(\mathbb E|z|^2)^2\). If \(3\lambda_{\min}(\Sigma)\ge K_N\mu_2\), \(Q\) contains the disk of radius \(r_0=\sqrt{K_N\mu_2}\), as does the same-area regular \(N\)-gon by the centered inradius-area comparison. Indeed, move \(Q\)'s supporting lines to tangency with that disk and apply Jensen to the half-angle tangents; the resulting \(n\)-gon's area is at least \(r_0^2 n\tan(\pi/n)\ge r_0^2 N\tan(\pi/N)\). Apply the [Fejes Tóth monotone moment lemma](https://real.mtak.hu/201423/1/cut_MATKUTINT_8_1_-_2_1963_pp53_-_57.pdf) to \(r^4-2r_0^2r^2\) clipped constant on this common disk. The clipping corrections are equal and cancel. As in the complete degree-four proof, for area \(A\) and second moments \(I_Q,I_0\) this yields
\[
K(Q)\ge K_N\big[1+(1-I_0/I_Q)^2\big].
\]
Equality \(K(Q)=K_N\) forces \(I_Q=I_0\), and fixed-area quadratic moment equality forces regularity with \(N\) effective vertices. The exact side-count extension follows from [Gruber, eqs. (3),(7)](https://www.dmg.tuwien.ac.at/gruber/gruber_arbeiten/short1.pdf) or fixed-area approximation by adding strict vertices for the monotone comparison, followed by the strict quadratic regular moment formula for equality. For scalar covariance the inradius condition is automatic, since \(3\lambda_{\min}=(3/2)\mu_2\) and \(K_N\le7/5\) for \(N\ge4\). No fourth isotropy assumption is needed for this argument.

Four equally spaced projective normals \(\theta_j=\theta_0+j\pi/4\), \(0\le j<4\), interpolate every complete homogeneous degree through three and satisfy
\[
\sum_{j=0}^3 (n_j\cdot z)^4=(3/2)|z|^4.
\]
The isotropic second moments, zero centered cubic tensor, and regular radial fourth moment are therefore all measured through this restricted menu. The above equality argument fixes the shape and the second moment fixes scale. More generally any four-ray menu whose degree-four row span contains \(|z|^4\) gives the same global conclusion.

## 2. Exact rank and local aliases for menus of at most four rays

Let \(W_j=\operatorname{span}\{(n_i\cdot z)^j\}\) for \(j\ge1\), and \(W=\bigoplus_{j=1}^4W_j\). The univariate Vandermonde argument in a nonvertical normal coordinate chart gives \(\dim W_j=\min(m,j+1)\) for \(m\) distinct projective normals. For \(N\ge7\), the independently checked complete normalized regular degree-four derivative has rank 13 out of 14 rows. The only relation among those rows, up to scalar, is the derivative of the polynomial test
\[
|z|^4-\lambda |z|^2,\qquad
\lambda=2\,\mathbb E_P|z|^4/\mathbb E_P|z|^2.
\]
This follows since both radial tests see only the cyclic average of the tangent data, and only common scale there. Thus the restricted rank is \(\dim W\) minus one if both radial tests belong to \(W\), and is \(\dim W\) otherwise. For \(m\ge3\), the quadratic radial test is always in \(W_2\).

When the restricted rank is \(\dim W\), choose independent rows of \(W\) as coordinates of the data. The map is a submersion at \(P\), giving a local exact-data fiber of dimension \(2N-\dim W\) in the open strict \(N\)-vertex chart. The chart represents distinct unlabelled polygons locally after fixing the cyclic start; every polygon in that fiber is a valid competitor. Conversely, a polygon with at most \(N\) vertices sufficiently near \(P\) has exactly \(N\): pick a fixed strictly exposing normal for each regular vertex, and the associated maximizing vertices of a nearby polygon lie in \(N\) disjoint neighborhoods of those vertices. The regular orbit is an embedded one-dimensional curve in this fiber. Whenever its dimension exceeds one, this yields exact off-orbit aliases arbitrarily near \(P\). If the dimension is one, the orbit fills a neighborhood in the fiber by the local manifold chart.

For \(m\le3\), the quartic radial polynomial lies in \(W_4\) precisely when \(m=3\) and the axes are equally spaced. To prove it, put \(z_i=e^{2\mathrm i\theta_i}\). The cosine-power expansion says that a real weighted combination of the fourth powers is radial and nonzero exactly when after rescaling the weights,
\[
\sum_i a_i=1,\quad \sum_i a_i z_i=0,\quad \sum_i a_i z_i^2=0.
\]
With \(V\) having columns \((1,z_i,z_i^2)^{\mathsf T}\), these equations give \(V\operatorname{diag}(a_i)V^*=I_3\). At least three columns are necessary. For three distinct nodes the square Vandermonde is invertible, so its weights are positive and the weighted columns form a unitary matrix. Their norms give \(a_i=1/3\); orthogonality gives primitive cube-root ratios \(z_i/z_j\), hence equal projective spacing. The converse is direct. For these three rays the measured sums give the radial second and fourth moments, and the strict local radial-ratio minimum modulo scale and rotation (companion radial-ratio Hessian proof) gives local orbit identification. This does not leverage the absent fourth independent cubic row and is not a global result. Any other menu of at most three normals has \(\dim W\le11\) independent rows for \(N\ge7\), hence a fiber of dimension at least three by the above criterion.

For \(m=4\), choose a homogeneous quartic \(Q(X,Y)\) whose four linear factors vanish on the respective directions (as lines through the origin). In the Fischer pairing \(\langle f,g\rangle=f(\partial_X,\partial_Y)g(0,0)\), it spans \(W_4^\perp\), because pairing with \((n_i\cdot z)^4\) is \(4!Q(n_i)\). Thus the quartic radial test belongs to \(W_4\) if and only if \(\Delta^2Q=0\); the rank is then 12 (otherwise 13). In particular the four directions of slopes \(0,1,2,3\) have
\[
Q=Y(Y-X)(Y-2X)(Y-3X)
  =Y^4-6XY^3+11X^2Y^2-6X^3Y,\qquad \Delta^2Q=112.
\]
For every \(N\ge8\) their exact fiber has dimension \(2N-13\ge3\) near \(P\), whereas the equally spaced four-ray menu identifies that same regular orbit globally. At \(N=7\) these nonradial quartic-span menus yield rank 13 and an exact local rotation fiber.

## 3. Orientation scalars and lower-\(N\) scope

The equally spaced four rays retain all cubic and lower rows and both real harmonic-2 quartic rows. They therefore retain rank \(2N-1\) for \(N=5,6\) by the regular Fourier count. Two degree-\(N\) directional moments with independent \(N\)-th harmonic phases give global orientation and unrestricted local pairwise Lipschitz in both cases. In fact any four-ray menu has full transverse rank for \(N=5\) already at degree three, without implying its global orbit recovery. The general local classification in section 2 is asserted only for \(N\ge7\).

At \(N=7\), the equally spaced four rays have rank 12; their kernel is rotation plus one real deformation in the aliased \(\ell=3,-4\) block. In a degree-seven directional row, the only nonrotation harmonic acting on that deformation is the \(\ell=3\) component; \(\ell=1\) and the aliased \(\ell=5\) are in already complete blocks. The degree-seven harmonic-3 edge test is \(w^3|w|^4\). It is independent of the pure degree-three row \(w^3\) by the same paired integral proof as in the all-degree rank note, which works with any strictly increasing radial weight, in this case \(|w|^4\). Thus on the extra null tangent its directional response is a nonzero frequency-3 sinusoid, while on rotation it is a frequency-7 sinusoid. The two functions are linearly independent, so a generic pair of direction choices gives a nonzero Jacobian minor and distinct \(7\)-th harmonic phases. These two added moments give global orientation and pairwise local Lipschitz at \(N=7\), though independence of the orientation phases alone is not asserted to guarantee the derivative minor in this four-ray menu.


Phase independence really is weaker than the derivative requirement at \(N=7\). Take a regular heptagon with a vertex on the positive \(x\)-axis, and the four equally spaced baseline axes starting at angle zero. Reflection across the \(x\)-axis preserves this baseline, up to permutation and signs of rows. Its two-dimensional derivative kernel consists of reflection-odd directions: rotation is odd, and the missing \(\operatorname{Im}\mathbb E z^4\) derivative is reflection-odd and nonzero on the other kernel direction, which can thus be chosen odd by antisymmetrization. The first added scalar \(\mathbb E x^7\) is reflection-even and annihilates the whole kernel. Add the projection scalar at angle \(\pi/14\) as the second; its seventh-harmonic phase differs by \(\pi/2\), so these two scalars identify the orientation globally, but together cannot give a full-rank derivative or pointwise Lipschitz. This is an exact distinction between the two calibration goals.

For \(N\ge8\) no degree-four baseline with at most four rays plus two differentiable scalar rows can give even pointwise Lipschitz at \(P\): the rank is at most \(13+2<2N\). This derivative obstruction does not preclude global identification with the equally spaced four-ray baseline and two orientation phases.

### A four-ray rank drop already at \(N=6\)

The \(N\ge7\) rank criterion is not extrapolated downwards. An explicit special quartet drops rank at the regular hexagon. In its \(\ell=2,-4\) Fourier block, the edge pairs \((A,B/\mathrm i)\) for the degree-two \(\ell=2\), degree-four \(\ell=2\), and degree-four \(\ell=-4\) rows are, respectively,
\[
(4/3,\sqrt3/3),\qquad (11/10,3\sqrt3/10),\qquad (2/5,-2\sqrt3/5).
\]
The determinants with the first pair are \(\sqrt3/30\) and \(-2\sqrt3/3\); the phase matrix for \(-4=2-6\) brings an extra minus sign. Consequently on the extra frequency-2 kernel of the cubic baseline, one can choose a real tangent with \(\dot M_{31}=1,\dot M_{04}=20\) (all moments probability-normalized, with subscripts indicating powers of \(z,\bar z\)). Its degree-four projected response along angle \(\theta\) is proportional to \(\cos(2\theta)+5\cos(4\theta)\). The four projective roots are determined by \(\cos(2\theta)=(-1\pm\sqrt{201})/20\); both values lie strictly between \(-1\) and \(1\). These four directions therefore lose one rank, giving rank 10 instead of the full rank 11 (at most one can be lost by removing one quartic row). Their quartic annihilator is proportional to \(6X^4-30X^2Y^2+4Y^4\) and also satisfies \(\Delta^2Q=0\). Thus this particular rank-dropping quartet still gives global degree-four orbit identification by section 1. Equally spaced four rays keep rank 11 at \(N=6\).

Analytic only, not Lean-compiled. Dependencies are the complete regular degree-four orbit theorem (for the five-ray guarantee), the independently audited degree-four and all-degree Fourier ranks, and the strict local radial-ratio Hessian. Arbitrary triples are not globally sufficient. For the controlled equispaced design and N≥6, see the separate cap theorem. No prior-work priority claim.

Read with the [regular Fourier tangent calculation](https://github.com/Sodelin/Research-Commons/blob/a1b6c0583a8c51be1ee206f78a97188c71af123b/research/2026-12-10-proofbridge-sharp-degree-four-a10-and-weighted-6655/degree-four-rank-and-stability.md) and the [strict local radial Hessian](https://github.com/Sodelin/Research-Commons/blob/ff656b1ed54b1550bffffc7e607d5cee809c7f3a/research/2026-12-10-proofbridge-normalized-regular-fiber-and-mixed-pumps/radial-ratio.md). The flat-uniform estimate is also developed in [the companion radial note](flat-uniform-radial-rigidity.md).
