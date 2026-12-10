# Sharp two-scalar calibration at regular polygon references

Let \(P\) be a regular \(N\)-gon, \(N\ge3\). The baseline contains all planar polynomial moments of total degree at most \(N-1\), raw or probability-normalized. This baseline can be realized by enough fixed directional moments through that degree. Center coordinates at its measured centroid.

1. At \(P\), the baseline vertex Jacobian has **exactly one-dimensional kernel**, the infinitesimal rotation, in both raw and probability-normalized versions.
2. No single additional fixed actual direction, even its entire chord profile, achieves both global identification and pairwise local injectivity at this \(P\). On the regular rotation orbit one direction always leaves the reflection ambiguity, except at symmetric points where opposite rotations are locally indistinguishable.
3. Two degree-\(N\) scalar directional moments whose normal angles differ by a nonmultiple of \(\pi/N\) give a full local Lipschitz inverse near \(P\) among unrestricted strict \(N\)-gons. They identify the rotation orbit globally. The rotation orbit is the entire baseline fiber among positive-area convex polygons with at most \(N\) vertices: the raw proof below uses the classical fixed-area extremum, and the [normalized profile proof](normalized-regular-fiber.md) does not require a known area. Thus two scalars are sharp for simultaneous global identification and pairwise local Lipschitz stability in either version.

## Exact nullity

Orient the boundary counterclockwise. Each edge is parametrized by centered arclength \(t\in[-1,1]\) after a common rescaling. Its outward normal velocity \(\nu_i(t)\) is affine in \(t\). Let \(L_j\) be its supporting-line equations oriented positive in the interior, with equal normalization for corresponding edges. The degree-\(N-1\) polynomial \(B_i=\prod_{j\ne i}L_j\) isolates edge \(i\) in the first variation. It restricts to a positive even weight on its open segment, because reflection in the perpendicular axis through its midpoint permutes all other lines and reverses the edge parameter. If the raw derivatives vanish, the weighted integral of \(\nu_i\) against \(B_i\) therefore forces its constant part to vanish: \(\nu_i(t)=c_i t\).

For consecutive edges \(i,i+1\), use \(B_{i,i+1}=\prod_{j\notin\{i,i+1\}}L_j\), degree \(N-2\). Reflection in the line through the center and their common vertex swaps these edges and reverses their counterclockwise parameters. The coefficient of \(c_i\) is nonzero: the common vertex is \(t=1\) on edge \(i\), so there \(B_{i,i+1}=B_i/[C(1-t)]\) for \(C>0\), and
\[
\int_{-1}^{1}\frac{t B_i(t)}{1-t}\,dt>0
\]
by pairing \(t,-t\) (the apparent endpoint factor cancels). The other coefficient is its negative by reflection. Thus consecutive \(c_i\)'s are equal. An infinitesimal rotation has a common nonzero slope \(c_i\) on all edges. Edge normal traces determine every vertex velocity via its two nonparallel incident normals, so this is exactly the kernel.

For the normalized baseline, a kernel velocity means \(D M_F[h]=c M_F(P)\) for every tested polynomial, with \(c=D A[h]/A\). To clear \(c\), use the degree-two polynomial
\[
F(z)=|z|^2-\frac1{|\partial P|}\int_{\partial P}|z|^2\,ds .
\]
Its restriction to each edge is even and integral-zero, so annihilates every affine normal velocity. But its bulk integral is nonzero. If \(\rho>0\) is the common distance from center to supporting lines, the divergence theorem yields \(\rho|\partial P|=2A\) and \(\rho\int_{\partial P}|z|^2 ds=4\int_P |z|^2dA\). Thus the boundary mean is twice the interior mean and \(\int_P F=-\int_P|z|^2<0\). So \(c=0\), proving the same exact kernel.

## Rotation orbit and the impossibility of one extra direction

Write \(z=x+iy\). Under rotation through \(2\pi/N\) the complex mixed monomial \(z^p\bar z^q\) acquires phase \(e^{2\pi i(p-q)/N}\). For \(p+q<N\), unless \(p=q\) the corresponding integral vanishes by regular symmetry; when \(p=q\) it is rotation-invariant. Thus the whole orbit of rotated copies has identical baseline data, raw or normalized.

A ray with normal angle \(\alpha\) measures the pushforward along its normal coordinate. Reflecting a polygon in the line through its centroid parallel to that normal leaves the entire pushforward unchanged, and sends orbit angle \(\theta\) to \(2\alpha-\theta\) modulo \(2\pi/N\). If this changes the target, there is an exact distinct orbit alias after the extra profile. If it fixes the target, then the two regular rotations \(\theta+\delta,\theta-\delta\) have equal baseline and extra full profile for every small \(\delta\), so there is no pairwise local injectivity near the reference. For an individual polynomial scalar from that direction the reference derivative also vanishes along rotation at a fixed point, preventing a reference-local Lipschitz estimate. Hence calibration of the one direction to the reference cannot achieve both goals.

## Explicit two scalar solution

For the unit-circumradius reference with vertex \(1\) let \(\zeta=e^{2\pi i/N}\). The pure complex degree-\(N\) moment is nonzero: triangulate from the center, and on each triangle the signed-fan moment is
\[
\frac{\sin(2\pi/N)}{(N+1)(N+2)}
\sum_{j=0}^N \zeta^j
=\frac{\sin(2\pi/N)}{(N+1)(N+2)}.
\]
The \(N\) triangles add with identical phase. The same conclusion holds for other radii by scaling and for normalized moments by division by area. Under rotation by \(\theta\), it is multiplied by \(e^{iN\theta}\). Expanding a real directional \(N\)-th power, rotation symmetry kills every angular-frequency term except \(\pm N\) and, when \(N\) is even, the frequency-zero radial term. Accordingly the data at angle \(\alpha\) have the form
\[
C_0+C_1\cos(N(\theta-\alpha)),\qquad C_1\ne0.
\]
Two such values recover \(\cos(N\theta)\) and \(\sin(N\theta)\) when \(\sin(N(\alpha_1-\alpha_2))\ne0\). They identify the orbit polygon and have a nonzero derivative along the rotation at every orbit point. Since the baseline kernel is exactly that tangent, the augmented Jacobian has full vertex rank even when allowed all nearby strict polygon competitors, and the inverse function theorem gives local Lipschitz stability.

## Entire raw baseline fiber

The fixed-area polar moment inequality in this paragraph is the classical Fejes Tóth moment lemma; here is its elementary quadratic proof for this setting (see also the explicitly attributed Lemma 2.3 in [*Asymptotic Optimality of the Triangular Lattice*](https://link.springer.com/article/10.1007/s00220-021-04216-6)). Let a positive-area convex \(n\)-gon with \(n\le N\) have centroid at the origin. Triangulate from the centroid. Write \(A_i\) for fan triangle areas, \(r_i,r_{i+1}\) for adjacent radii, and \(\theta_i\in(0,\pi)\) for adjacent angular gaps, summing to \(2\pi\). The polar moment contribution is
\[
I_i=\frac{A_i}{6}(r_i^2+r_{i+1}^2+r_ir_{i+1}\cos\theta_i)
\ge A_i^2\,\frac{2+\cos\theta_i}{3\sin\theta_i}.
\]
This uses \(r_i^2+r_{i+1}^2\ge2r_ir_{i+1}\) and \(A_i=r_ir_{i+1}\sin\theta_i/2\). By Cauchy,
\[
I\ge\frac{A^2}{\sum_i g(\theta_i)},\qquad g(\theta)=\frac{3\sin\theta}{2+\cos\theta}.
\]
On \((0,\pi)\), \(g''=6\sin\theta(\cos\theta-1)/(2+\cos\theta)^3<0\). Hence Jensen bounds the denominator by \(n g(2\pi/n)\), which strictly increases in \(n\ge3\) because \(g(0)=0\) and \(g(\theta)/\theta\) strictly decreases. So \(I\ge A^2/[N g(2\pi/N)]\), with equality requiring \(n=N\), all radii equal, and equally spaced angles. Thus equality is attained only by regular centered \(N\)-gons.

The raw baseline contains centroid, area and polar moment (since \(N-1\ge2\)); these are at the regular minimum. Every candidate is therefore a regular \(N\)-gon at the same radius and center, i.e. on the rotation orbit. Normalized baseline plus a known area has the same conclusion. The calibrated requirements are therefore exactly two at these references: one full ray cannot give both global and local recovery, while two scalar degree-\(N\) measurements do.

## Independent checks for small normalized cases

For triangles, covariance fixes an affine shape up to physical orthogonal rotation/reflection and gives area through \(\det(\mathrm{Cov})=A^2/108\), so the preceding entire-fiber conclusion follows.

For quadrilaterals, the complete normalized degree-three baseline of a square has zero centered cubic tensor and isotropic covariance. In affine coordinates along its diagonals through their intersection, any strict quadrilateral has vertices \((a,0),(0,c),(-b,0),(0,-d)\) with \(a,b,c,d>0\). Its normalized \(x\)-profile is triangular with support \([-b,a]\) and mode zero. Direct integration gives the centered third \(x\)-moment
\[
\frac{(a-b)(2a+b)(a+2b)}{270},
\]
and analogously \((c-d)(2c+d)(c+2d)/270\) for \(y\). Vanishing of the full centered cubic tensor is affine-invariant, so \(a=b,c=d\). It is a parallelogram, and a parallelogram with isotropic covariance is a square (it is an affine image of a square, and the matrix sends covariance to a scalar multiple of the identity only for a similarity). Its normalized covariance then fixes radius. A triangle competitor has nonzero centered cubic tensor: in unit simplex coordinates its \(x\)-marginal has nonzero third centered moment, and the nonvanishing is affine-invariant. Thus the at-most-four normalized fiber is also exactly the square rotation orbit. The [separate normalized profile proof](normalized-regular-fiber.md) supplies the all-size characterization without either small-case computation.

These are analytic calibration results, not new claims about the classical moment extremum, and not Lean-compiled.
