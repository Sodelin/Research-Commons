# Exact degree four for normalized regular polygon orbit identification

## Result

For every \(N\ge5\), the exact minimum total degree of complete probability-normalized mixed moments identifying a centered regular \(N\)-gon's orbit among positive-area convex polygons with at most \(N\) extreme vertices is **four**. Degree four suffices even without knowing area. Degree three fails: scale a centered square to have the same normalized second radial moment; both polygons have isotropic second tensor and zero third tensor, so their complete normalized degree-three data agree but the shapes differ.

The upper result follows from a more general radial extremum **within the fourth-order isotropic, zero-cubic class**. For a centered convex polygon \(Q\) with at most \(N\) sides, assume its covariance is scalar, its third tensor is zero, and its fourth tensor is rotationally invariant. Let
\[
A=|Q|,\quad I=\int_Q |z|^2\,dA,\quad J=\int_Q |z|^4\,dA,\quad K(Q)=AJ/I^2.
\]
Let \(I_0,J_0\) be the radial integrals of the centered regular \(N\)-gon of area \(A\), and \(K_N=AJ_0/I_0^2\). Then, for \(N\ge4\),
\[
K(Q)\ \ge\ K_N\left[1+\left(1-\frac{I_0}{I}\right)^2\right],
\]
and equality \(K(Q)=K_N\) forces \(Q\) to be regular with exactly \(N\) sides. No minimum claim for polygons lacking these tensor constraints is made.

## 1. A lower inradius bound from one-dimensional concavity

Choose any unit projection, and normalize its coordinate random variable \(X\) to variance one. Let its support be \([-a,b]\), \(a,b>0\), and write \(\kappa=\mathbb E X^4\). The assumed isotropy and centered third tensor give \(\mathbb E X=\mathbb E X^3=0\) and \(\kappa=\tfrac32 K(Q)\): averaging the fourth power of a directional projection over the unit circle gives \(3|z|^4/8\), while its variance is \((I/A)/2\). In fact \(\kappa>2\). To see this, let \(\rho(\theta)\) be the radial boundary about the interior centroid. Then
\[
K(Q)=\frac43\frac{\left(\int\rho^2\right)\left(\int\rho^6\right)}
                            {\left(\int\rho^4\right)^2}>\frac43
\]
by Cauchy, with equality only for a centered disk, not a polygon.

The concave piecewise-affine projection density on \([-a,b]\), using one-sided endpoint heights, is a nonnegative mixture of triangular tents with that fixed pair of endpoints (see [Csiszár–Móri, Example 5](https://mori.web.elte.hu/cikkek/convex.pdf) for this classical representation). To verify this, subtract the linear interpolation of the endpoint heights and form one unit-height tent for each interior slope drop. Scale those tents to match their respective slope jumps, then use the two endpoint-mode tents for the affine endpoint interpolant. After normalization all components have unit mass because the original unit-height tents have the same area \((a+b)/2\). A unit-mass tent with mode \(Z\in[-a,b]\) is the projection of the uniform triangle with projected vertex levels \(-a,b,Z\), including either endpoint as mode. Thus the normalized \(X\) law is represented by a random mode \(Z\) and conditional uniform-simplex barycentric coordinates.

Set \(B_k=\tfrac12(k+1)(k+2)\mathbb E X^k\). Conditional on \(Z\), \(B_k\) is the complete homogeneous polynomial \(h_k(-a,b,Z)\), by expanding the barycentric powers and integrating the simplex monomials. Its generating function is
\[
\sum_{k\ge0}B_k s^k
=\frac{1}{(1+a s)(1-b s)}\,\mathbb E\frac{1}{1-Zs}.
\]
With \(m=b-a\) and \(q=ab\), multiplication by \(1-ms-qs^2\), together with the first four moments of \(X\), gives
\[
\mathbb E Z=-m,\quad \mathbb E Z^2=6-q,\quad
\mathbb E Z^3=-6m,\quad \mathbb E Z^4=15\kappa-6q.
\]
Now \(Z^2(Z+a)(b-Z)\ge0\). Taking expectations,
\[
15\kappa\le12q-q^2-6m^2.
\]
Write \(x=a^2\), so \(m^2=q^2/x-2q+x\). Completing the square in \(q\),
\[
12q-q^2-6m^2=24q-(1+6/x)q^2-6x
\le \frac{6x(18-x)}{x+6}.
\]
For \(0<x\le3\) this upper bound is at most 30, since 30 minus this upper bound equals \(6(x-3)(x-10)/(x+6)\ge0\). This contradicts \(15\kappa>30\). Hence \(a^2>3\); reverse the normal for \(b^2>3\). Undoing the variance normalization, every supporting-line distance squared from the centroid is \(>\tfrac32(I/A)\).

## 2. Clip the supporting quartic and apply the monotone moment lemma

For the regular \(N\)-gon, fan integration at circumradius one gives \(I_0/A=(2+c)/6\), \(J_0/A=(7+6c+2c^2)/45\), where \(c=\cos(2\pi/N)\); the factor of scale cancels in \(K_N\). Thus \(K_N=(4/5)(7+6c+2c^2)/(2+c)^2\le7/5<3/2\) for \(N\ge4\), since the fraction is decreasing on \(0\le c<1\). Put
\[
r_0^2=\frac{J_0 I}{I_0^2}=K_N\,I/A.
\]
By section 1 the disk of radius \(r_0\) lies in \(Q\). It also lies in the centered regular \(N\)-gon \(P_A\) of the same area: move each support line of \(Q\) inward to distance \(r_0\) to obtain a contained tangential \(n\)-gon, \(n\le N\), of area \(r_0^2\sum_i \tan(\beta_i/2)\ge r_0^2 n\tan(\pi/n)\ge r_0^2 N\tan(\pi/N)\), where \(\beta_i\) are the positive outward normal gaps summing to \(2\pi\). The last inequality uses monotonicity of \(\tan x/x\). Thus \(A\) is at least the area of a regular circumscribed \(N\)-gon of inradius \(r_0\).

The radial function \(f(r)=r^4-2r_0^2r^2\) is nondecreasing for \(r\ge r_0\). Define its clipped version to be constant \(f(r_0)\) below \(r_0\) and unchanged above. Apply [Fejes Tóth's monotone moment lemma (1963), Lemma 3](https://real.mtak.hu/201423/1/cut_MATKUTINT_8_1_-_2_1963_pp53_-_57.pdf) to this continuous nondecreasing radial integrand at fixed area and side count. The regular comparison at the same area also decreases the moment as the allowed side count goes from \(n\) to \(N\). Both statements are explicitly recorded as (3) and (7) in [Gruber's analytic proof of the Fejes Tóth theorem](https://www.dmg.tuwien.ac.at/gruber/gruber_arbeiten/short1.pdf); that proof treats increasing smooth functions and passes to nondecreasing functions by approximation (for this clipped function add a small increasing quadratic). Because \(Q,P_A\) share the entire disk of radius \(r_0\), removing the clipping subtracts exactly the same disk integral on both sides. Therefore
\[
J-2r_0^2 I\ge J_0-2r_0^2 I_0.
\]
Substitute \(r_0^2=J_0 I/I_0^2\) and rearrange:
\[
J\ge\frac{J_0}{I_0^2}\big[I^2+(I-I_0)^2\big].
\]
If \(K(Q)=K_N\), this forces \(I=I_0\). Equality in the classical quadratic polygon moment lemma then makes \(Q\) regular with \(N\) sides; for completeness, on a centroid fan triangle of angle \(\theta_i\) and area \(A_i\) its polar second integral is at least \(A_i^2(2+\cos\theta_i)/(3\sin\theta_i)\) by AM-GM on the endpoint radii. Cauchy and strict concavity of \(3\sin\theta/(2+\cos\theta)\) bound the total below by the regular value at fixed area, with equality only for \(N\) equally spaced equal-radius vertices.

## 3. Exact minimum four for normalized orbit data

For a centered regular \(N\)-gon with \(N\ge5\), the second and fourth tensors are isotropic and its third is zero, since the nonzero angular harmonics through degree four are not multiples of \(N\). Any normalized degree-four alias has exactly these properties and \(K=K_N\), so is regular by the preceding inequality. The common normalized second moment then fixes circumradius, and the means fix the center; the only remaining freedom is rotation. Conversely the regular orbit indeed has the same normalized data through degree four. A scaled square matches all normalized moments of degrees at most three (but not degree four), proving sharpness.

This resolves the unrestricted **fiber** despite the tensor assumptions in the inequality, since those assumptions are part of the measured data. It does not assert that a general anisotropic polygon minimizes the radial ratio at a regular shape. Analytic proof, not Lean-compiled.

## Measurement scope

The earlier [annular profile proof](https://github.com/Sodelin/Research-Commons/blob/ff656b1ed54b1550bffffc7e607d5cee809c7f3a/research/2026-12-10-proofbridge-normalized-regular-fiber-and-mixed-pumps/normalized-regular-fiber.md) gives sufficiency of degree N−1 for all N≥3. For N=3 the exact minimum is 2, since centroid alone does not distinguish centered triangles; for N=4 it is 3, since a scaled centered equilateral triangle shares the square's lower normalized moments. Thus the exact degree for global orbit identification is min(N−1,4) across N≥3. Five distinct fixed unoriented axial normals (angles modulo π) suffice to recover the complete degree-four mixed data by homogeneous polynomial interpolation (for each degree k≤4, k+1 projective directions determine a degree-k binary form). The two extra degree-N scalars from the earlier calibration can then recover orientation globally when N times their angular difference is not a multiple of π. This does not inherit the earlier pairwise local Lipschitz claim for the baseline through N−1; the [exact tangent rank calculation](degree-four-rank-and-stability.md) already rules out ambient pointwise Lipschitz for N≥8 with just two additional smooth scalar rows. This work does not claim priority or unrestricted radial-ratio minimization.
