# Partial extremum results for the normalized radial moment ratio

Let \(K=\mathbb E|Z|^4/(\mathbb E|Z|^2)^2\) for the uniform probability law of a convex polygon, with radii measured from the specified center. The unrestricted global assertion over centroid-centered convex polygons with at most \(N\) vertices is **not proved here**. Two exact scoped results follow: regular is a strict local minimizer modulo scaling and rotation; it is the unique global minimizer among polygons tangential about the measurement center. The normalized regular full-fiber proof uses a different profile-sign argument and does not depend on this conjecture.

## Exact global minimum in the tangential subclass

Suppose the origin is an incenter and every side is tangent to the same centered circle of radius \(a>0\). Let \(n\le N\) be the side count and let \(\theta_i\in(0,\pi/2)\) be half the successive outward normal gaps, so \(\sum_i\theta_i=\pi\). Write \(u_i=\tan\theta_i\), \(U_j=\sum_i u_i^j\). Each gap contributes two radial half-sectors \(0\le\phi\le\theta_i\), with radial boundary \(a\sec\phi\). Thus the angular radial integrals of powers 2, 4, 6 are, respectively,
\[
2a^2U_1,\quad 2a^4(U_1+U_3/3),\quad
2a^6(U_1+2U_3/3+U_5/5),
\]
by the substitution \(t=\tan\phi\). The area integrals of \(|z|^{0},|z|^2,|z|^4\) are these three angular integrals divided by \(2,4,6\). Therefore, with \(M=U_3/U_1\),
\[
K=\frac43\left(1+\frac{U_5/(5U_1)-M^2/9}{(1+M/3)^2}\right)
\ge \frac43\left(1+\frac4{45}\frac{M^2}{(1+M/3)^2}\right).
\]
Here \(U_5/U_1\ge M^2\) by Cauchy on the \(u_i\)-weighted law. Also \(M\ge(U_1/n)^2\ge\tan^2(\pi/n)\ge\tan^2(\pi/N)\), from Jensen for the cube and the tangent. The displayed function of \(M>0\) is strictly increasing. Equality holds exactly when \(n=N\) and all \(\theta_i\) agree, i.e. for a regular polygon. In particular the regular reference value is
\[
K_N=\frac43\left(1+\frac4{45}
     \frac{\tan^4(\pi/N)}{(1+\tan^2(\pi/N)/3)^2}\right).
\]
This proves no inequality for general nontangential polygons.

## Exact strict local minimum for \(N\ge4\)

Start at a circumradius-one regular \(N\)-gon centered at the origin, and parameterize nearby polygons containing the origin by vertex polar data \(r_i=e^{v_i}\) and consecutive gaps \(\phi_i=h+\delta_i\), \(h=2\pi/N\). Use scale invariance to fix \(\sum_i v_i=0\), and \(\sum_i\delta_i=0\) identically. The common base angle represents a rotation and drops out. Put
\[
m_i=(v_i+v_{i+1})/2,\qquad d_i=(v_{i+1}-v_i)/2.
\]
For the fan triangle from 0 to vertices \(i,i+1\), its area \(A_i\), polar second integral \(I_i\), and fourth integral \(J_i\) are
\[
\begin{aligned}
A_i&=\tfrac12 e^{2m_i}\sin\phi_i,\\
I_i&=\tfrac1{12}e^{4m_i}\sin\phi_i\,(2\cosh(2d_i)+\cos\phi_i),\\
J_i&=\tfrac1{90}e^{6m_i}\sin\phi_i\,(6\cosh(4d_i)+1+2\cos^2\phi_i+
                                      6\cos\phi_i\cosh(2d_i)).
\end{aligned}
\]
These follow from the degree-two and degree-four monomial moments of uniform simplex barycentric coordinates. Summing over fan triangles gives \(K=AJ/I^2\).

All linear terms in \(A,I,J\) cancel on the normalized chart, since \(\sum_i m_i=\sum_i\delta_i=0\). Write \(c=\cos h\) and \(D=(c+2)(2c^2+6c+7)\). Directly expanding the three displayed expressions through degree two and taking \(\log A+\log J-2\log I\) gives the quadratic term
\[
\frac1N\sum_i \left(4m_i^2+B m_i\delta_i+C\delta_i^2+E d_i^2\right),
\]
where
\[
B=-\frac{4\sin h\,(c+4)(2c+1)}{D},\qquad
C=\frac{(1-c)(c+4)(2c+1)}{D},\qquad
E=-\frac{4(c^2-6c-10)}{D}.
\]
For example, the angle factors of \(I,J\) at \(d_i=0\) are \(G_2=\sin\phi(2+\cos\phi)\), \(G_4=\sin\phi(7+6\cos\phi+2\cos^2\phi)\). Their second derivatives at \(h\) are \(-\sin h(2+4c)\) and \(-\sin h(3+24c+18c^2)\), respectively, giving the stated \(C\). The other coefficients follow by the exponential and hyperbolic-cosine expansions. One has
\[
16C-B^2=\frac{16(c-1)(c+4)(2c+1)(c^2-6c-10)}{D^2}>0
\]
and \(E>0\) for \(0\le c<1\), the range \(N\ge4\). Hence the quadratic form is strictly positive except when all \(m_i,d_i,\delta_i\) vanish, equivalent to the normalized polygon being unchanged up to rotation. This proves strict local minimality even in the chart of nearby polygons containing the same evaluation origin, so in particular on the subset whose centroid is that origin. It does not imply global optimality.

## Degree question for exact normalized regular fiber

All regular polygons with at least four sides have zero centered cubic tensor and isotropic second moments. Scaling a square to match the second moment of a regular \(N\)-gon gives a distinct competitor with at most \(N\) vertices and identical degree-\(\le3\) normalized mixed data whenever \(N\ge5\). Thus degree at least four is necessary; degree \(N-1\) is sufficient by the separate exact profile theorem. For \(N\ge6\) no sharp degree between these bounds is asserted. In the subclass of competitors tangential about the measured centroid, degree four suffices by the exact ratio inequality above, followed by the normalized second moment fixing scale.

Exploratory checks used direct centroid recentering and fan integration of \(A,I,J\), with a seeded random local perturbation search (35 starts and 4,000 moves each per \(N=5,\ldots,14\)); the minimum observed was always the initialized regular value. This is numerical search, not interval or formal verification. The proofs in the first two sections are analytic, not Lean-compiled.

## Triangle case and related work

For any centroid-centered triangle the ratio is at least 8/5, with equality only for an equilateral triangle. Write it as a nonsingular linear image of an equilateral triangle and let lambda1, lambda2 be the squared singular values. Order-three rotation kills every nonradial angular frequency in the equilateral second and fourth tensors. The angular averages of x^4/r^4 and x^2y^2/r^4 are 3/8 and 1/8, and the radial moments are R^2/4 and R^4/10 by triangle integration. Thus the transformed ratio is (8/5) times [1+(lambda1−lambda2)^2/(2(lambda1+lambda2)^2)]. This verifies the triangle case only and does not settle the unrestricted global minimum for N≥4.

The ratio is a version of radial or spherical kurtosis; see [Kim–Schulz–Jung, §2](https://doi.org/10.1016/j.jmva.2020.104603) for rotationally symmetric laws. [Böröczky–Csikós](https://www.renyi.hu/~carlos/moment.pdf) concerns fixed-area moment comparisons, not this scale-free ratio. No priority claim is made.
