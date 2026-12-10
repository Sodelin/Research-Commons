# Flat-uniform support comparison and zero-cubic radial rigidity

Let \(Q\subset\mathbb R^2\) be a convex polygon with positive area, centroid zero, at most \(N\) extreme vertices, \(N\ge4\), and zero centered third tensor. Write \(A=|Q|\), \(I=\int_Q |z|^2\), \(J=\int_Q|z|^4\), \(\mu=I/A\), and \(\lambda_{\min}\) for the least eigenvalue of probability-normalized covariance. Then \(Q\) contains the disk of radius \(\sqrt{3\lambda_{\min}}\). In particular no fourth-tensor isotropy is needed for the following radial result.

Let \(I_0,J_0\) be those integrals for the centered regular \(N\)-gon of area \(A\), and let \(K_N=AJ_0/I_0^2\). If \(3\lambda_{\min}/\mu\ge K_N\), then
\[
K(Q):=\frac{AJ}{I^2}\ \ge\
K_N+2(3\lambda_{\min}/\mu-K_N)D+K_N D^2,
\qquad D=1-I_0/I\ge0.
\]
Equality \(K(Q)=K_N\) holds only for the centered regular \(N\)-gon up to orientation. For scalar covariance \(3\lambda_{\min}/\mu=3/2>K_N\), so there is a strictly linear inertia-deficit gain.

## Support from a flat comparison density

Any normalized projection in unit direction \(u\), divided by its standard deviation \(\sigma_u>0\), has a concave density \(f\) on its support interval. It has mean zero, variance one, and third moment zero. Let \(g\) be the uniform density on \([-\sqrt3,\sqrt3]\), so that all four moments of degrees zero through three agree.

On the overlap of the two intervals, the positive set of \(f-g\) is an interval (possibly empty or touching either end): superlevel sets of a concave function are convex. Any additional positive set can occur only in an \(f\) tail outside the uniform interval. If there is no such tail, there can be at most two sign changes; if there is exactly one tail, at most three, since the extra positive tail lies at an endpoint of the union support. Identically zero intervals and isolated endpoint values do not count. A nonzero integrable function with at most three such sign changes cannot annihilate all polynomials through degree three: take one linear factor at each sign switch, in a zero interval if present, and orient the product to make the integrand nonnegative and nonzero on a positive-measure set. Thus either \(f=g\) almost everywhere or \(f\) has positive tails on both sides. In either case the support contains \([-\sqrt3,\sqrt3]\).

Undo normalization and vary \(u\). Each oriented support value is at least \(\sqrt3\sigma_u\), so \(Q\) contains the covariance ellipsoid \(\{z:z^\top\operatorname{Cov}(Q)^{-1}z\le3\}\), hence the stated disk.

## Clipped monotone moment comparison

Put \(b=3\lambda_{\min}/\mu\) and \(r^2=b\mu\). Both \(Q\) and its same-area regular comparison contain the disk of radius \(r\). For the regular comparison this follows by moving the actual polygon supports inward to radius \(r\) and applying Jensen to the circumscribed area \(r^2\sum_i\tan(\beta_i/2)\), giving \(A\ge Nr^2\tan(\pi/N)\).

Clip \(s^4-2r^2s^2\) to its minimum value for \(s<r\). The resulting radial integrand is nondecreasing, so Fejes Tóth's moment lemma gives the same-area regular lower integral. The clipped disk corrections coincide, hence \(J\ge J_0+2r^2(I-I_0)\). Divide by \(I^2/A\) to obtain
\[
K(Q)\ge K_N(1-D)^2+2bD
=K_N+2(b-K_N)D+K_ND^2.
\]
The standard quadratic polygon moment lemma gives \(I\ge I_0\), with equality only for the regular \(N\)-gon. The regular fan formula \(K_N=(4/5)(7+6c+2c^2)/(2+c)^2\), \(c=\cos(2\pi/N)\ge0\), gives \(K_N\le7/5\). Primary reference for both moment comparisons: [Gruber, equations (3) and (7)](https://www.dmg.tuwien.ac.at/gruber/gruber_arbeiten/short1.pdf).

## Sparse data consequence

One need not measure all quartic coefficients. Any four fixed distinct projective normals measured through degree three recover all mixed coefficients in those degrees by homogeneous interpolation. Add only three directional fourth scalars at equally spaced projective normals \(\alpha,\alpha+\pi/3,\alpha+2\pi/3\). For each \(z\),
\[
\sum_{j=0}^2 (n_{\alpha+j\pi/3}\cdot z)^4=\frac98|z|^4
\]
by cancellation of the second and fourth angular harmonics. Thus these fourth measurements give the radial quartic as one weighted sum (one radial scalar if available directly). For a regular \(N\ge5\) reference this identifies its orbit globally, and two degree-\(N\) phases with \(\sin(N(\alpha_2-\alpha_1))\ne0\) fix the angle. This does not reduce the complete cubic baseline from four directions to three: three equally spaced normals miss one cubic harmonic.
