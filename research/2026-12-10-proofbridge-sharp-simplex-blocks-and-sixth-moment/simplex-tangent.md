# Quantitative cone fitting by a mass-matched tangent: improved global simplex blocks

For a convex body's calibrated cone projection in dimension \(d\ge2\), normalized moment residual \(\delta\) through degree 3 implies a fitted affine cone density whose mean, variance, and endpoints differ from the reference cone by \(O(\delta)\). The actual low support can extend left from that cone by at most \(O(\delta^{1/(d+1)})\); the actual high support can fall short by at most \(O(\delta^{1/d})\). More precisely the reference-compatible weighted defect to this fitted cone is \(O(\delta)\). As a consequence the cap-free \(d\)-ray menu has global area-free block Hausdorff rate
\[
O\!\left(\delta^{\,1/\max(d+1,d(d-1))}\right).
\]
For \(d\ge3\) this is \(1/[d(d-1)]\), an improvement over \(1/[(d-1)(d+2)]\). This corollary is intermediate: see [the sharp global modulus](simplex-global.md).

## 1. Choose a tangent cone at a prescribed relative position

In physical scalar coordinates let \(f\) be the normalized marginal, \(\phi=f^{1/(d-1)}\) concave on its support \([a,b]\). The reference is \(g_0(t)=d(1-t)^{d-1}\) on \([0,1]\); write \(k=d-1\). The [prior extraction by sign separation](https://github.com/Sodelin/Research-Commons/tree/79ff82e68d79998ae44b02fe95c1ffd56a2cd4ae/research/2026-12-10-proofbridge-cap-free-simplex-quartic-and-winding-six) already implies \(L^1\) convergence to \(g_0\) for small residual, and convergence of supports. On compact interior subintervals \(\phi\) then converges uniformly to the affine reference root, and its supergradients converge to that line's slope on smaller intervals (uniformly bounded concave graphs and secant bounds).

Set \(r_*=3/(d+2)\). Choose a tangent line \(\ell\) to \(\phi\) at \(t_*\) near \(r_*\), with negative slope \(-s\), whose root vanishes at \(B=t_*+\phi(t_*)/s\). Choose \(A\) so that \(\ell^k\mathbf1_{[A,B]}\) is a probability density; then writing \(L=B-A\), we have \(s^kL^d=d\). We require \((t_*-A)/L=r_*\), equivalently
\[
s=\frac{\phi(t_*)^d}{d(1-r_*)^d}.
\]
Such a tangent exists: bracket \(r_*\) with two fixed interior points. For the reference root the right hand side crosses its constant slope magnitude from above to below across those points; for nearby profiles the same strict brackets hold. The negative supergradient of a concave function is a monotone graph filling its jumps, and the right-hand side is continuous, so they intersect. Positivity and exact tangent domination imply \(B\ge b\) and \(A\ge a\), the latter because integrating \(\ell^k\) from \(a\) to \(B\) dominates the full mass of \(f\). The parameters \(A,B\) converge to \(0,1\).

Rescale to the fitted cone's interval \([0,1]\), denote both scaled densities again by \(f,g\), with \(g=d(1-t)^k\), and write \(z(t)=1-f(t)/g(t)\) on the open interval. It is nonnegative, equals zero at \(r_*\), is nonincreasing to that point from the left and nondecreasing from the right. To see the monotonicity, \(D=\ell-\phi\) is convex nonnegative and zero at contact. On the left \(D'\le-D/(r_*-t)\) almost everywhere, so \(D/\ell\) is nonincreasing there because \(\ell\) has root at 1. On the right \(D\) increases and \(\ell\) decreases. The map \(D/\ell\mapsto1-(1-D/\ell)^k\) is increasing. Above the actual support put \(z=1\); this only adds a monotone jump. The possibly extra competitor tail is to the left of zero, not to the right.

## 2. An exact one-signed skew defect dominates transport

Use the cone standardized-skew influence polynomial, in fitted coordinates,
\[
p(t)=t^3-\frac6{d+3}t^2+\frac6{(d+2)(d+3)}t .
\]
Its cone primitive is explicit:
\[
P_0(s)=\int_0^s p(t)g(t)\,dt
=\frac{3d}{(d+2)(d+3)}s^2(1-s)^d
       \left(1-\frac{d+2}{3}s\right).
\]
Thus \(P_0>0\) on \((0,r_*)\), \(P_0<0\) on \((r_*,1)\), and zeros at the endpoints and at contact. Let
\[
E=-\int_{\mathbb R} p(t)(f(t)-g(t))\,dt.
\]
Its terms are all nonnegative: the left tail \(-\int_{t<0}p f\), then the two Stieltjes integrals \(\int_0^{r_*}P_0(-dz)\) and \(\int_{r_*}^1(-P_0)dz\) by integration by parts. In fact
\[
\int |t|\,|f(t)-g(t)|\,dt\le C_d E. \tag{1}
\]
For the tail, \(-p(t)\ge c|t|\) on \(t<0\) in the uniformly bounded supports. For the two interior pieces, Fubini writes their weighted differences with kernels \(\int_0^s t g(t)\,dt\) against \(-dz(s)\) on the left and \(\int_s^1 t g(t)\,dt\) against \(dz(s)\) on the right. Away from an arbitrary fixed small contact neighborhood these are bounded by a multiple of \(|P_0(s)|\) (both vanish as \(s^2\) near 0 or as \((1-s)^d\) near 1). Near contact, take a fixed small \(\epsilon>0\) on each side. Convexity gives \(D(r_*\pm2\epsilon)\ge2D(r_*\pm\epsilon)\). The ratios of the bounded nonzero affine \(\ell\) at these points are close enough to one, so the increase in \(z\) away from contact between these two points is at least \(c\,z(r_*\pm\epsilon)\) (use \(D/\ell\) small there by interior convergence). Since \(|P_0|\) is bounded below on that fixed strip, its Stieltjes integral controls the entire nearer-contact variation. This proves (1).

All bounded-support raw moment differences through degree three are therefore \(O(E)\). Taylor expansion of standardized skew about \(g\) gives its loss equal to \(c_d E+O(E^2)\) with \(c_d>0\), by the influence formula. Here \(E\to0\) already from convergence of the fitted cone and measured profiles. The measured mean, variance, and cubic keep that loss \(O(\delta)\), since every affine cone has the reference standardized skew. Thus \(E=O(\delta)\), and (1) makes the fitted cone's first two moments agree with the measured reference to \(O(\delta)\). As that cone's shape is fixed, \(A=O(\delta), B=1+O(\delta)\) in original coordinates.

From (1) the missing high tail before \(B\) has integrated mass \(O(\delta)\), so \(B-b=O(\delta^{1/d})\). At the low end, if \(h=A-a\), a homothetic copy of the body near its low support point puts a fixed multiple of \(h^d\) probability at distance at least \(h/2\) below \(A\), by the uniform width bound. Thus (1) gives \(A-a=O(\delta^{1/(d+1)})\). Also in fitted units \(z(\eta)\le C\delta/\eta^2\) for \(\eta<r_*/2\), by monotone \(z\) and the left weighted integral on \([0,\eta]\). At any fixed interior point away from endpoints, \(z=O(\delta)\) by the same weighted bound and one-sided monotonicity (or zero at contact).

## 3. Transfer to actual section geometry

Take a real base slice at normalized fitted height \(\eta=\delta^{1/(d+1)}\) (inside actual support). At that slice its density differs relatively from the fitted cone by \(O(\delta/\eta^2)\), and at a fixed-level slice above half height, say \(3/4\) in original units, the relative defect is \(O(\delta)\). Construct the actual contained pyramid from that base to a high support point at \(b\). The true endpoint-rescaled section ratio \(q(t)=f(t)/(b-t)^{d-1}\) is increasing, and its values at the initial base and the fixed interior high slice differ relatively by at most
\[
O\left(\delta/\eta^2+\delta^{1/d}\right)
\]
since the fitted apex differs from \(b\) by \(O(\delta^{1/d})\). The fixed reference geometric scales keep all denominators uniformly nonzero at those two slices.

Use the previously proved section-deficit bound and midpoint transfer: on the low half, the contained pyramid misses at most that relative \((d-1)\)-volume fraction in every section, hence lateral Hausdorff error bounded by its \(1/(d-1)\)-th power; any high-section support surplus transfers by midpoint with the base to the low half. Below the initial base, the distance to it along rays toward the high point is at most \(O(\eta)\) by the low-end estimate. Therefore
\[
d_H(Q,\text{contained pyramid})
=O\left(\eta+(\delta/\eta^2+\delta^{1/d})^{1/(d-1)}\right).
\]
This is \(O(\delta^{1/\max(d+1,d(d-1))})\) with the above \(\eta\). Apply in all measured directions and use the existing weighted base-peeling argument to get the stated block modulus. The proof does not need an area floor, an actual cone-shape extremum for the full body, or a vertex bound.
