# Exact local ambiguity at noncentral references for three fixed X-ray views

For any fixed triple of distinct projective normal lines, there are strictly convex **noncentrally symmetric** hexagon references in whose every neighborhood are distinct strictly convex noncentral hexagons with the same exact full X-ray profiles in those three directions. More specifically, for the normals \(x,y,x+y\), this holds at every grid-diagonal reference of the companion two-perfect-projection theorem with \(u=v\in(0,1)\setminus\{1/2\}\). This is distinct from ambiguity near an affine-regular (central) reference.

Fix such a \(u\). For a real parameter \(t\) define a hexagon \(P_t\) by cyclic vertices
\[
 (u+t,0),\ (1+t,0),\ (1,u+t),\ (u,1+t),\ (0,1),\ (0,u),
\]
and let \(Q_t\) be its reflection across \(x=y\). At \(t=0\) the two are the same grid-diagonal strict noncentral hexagon. For small nonzero \(t\), both are still strict and noncentral by the strict orientation and nonequality of opposite vertex sums at the reference. They differ, because the vertex near \((u,0)\) is \((u+t,0)\) in the first and \((u,0)\) in the second.

The \(x\)- and \(y\)-projected vertex multisets of \(P_t\) are identical by a cyclic shift of the six coordinate values. In addition their first four directional area moments (orders 0,1,2,3) are exactly equal, as follows by direct symbolic signed-fan integration. The standalone replay verifies those four polynomial identities, for arbitrary symbolic \(u,t\). Here is why these exact checks certify the two complete profiles, not only four summaries.

For an arbitrary planar hexagon with cyclic vertices \(p_i\), write \(\ell_i=n\cdot p_i\) and \(\mu_d=\int_P(n\cdot x)^d dx\). From signed triangles from the origin, its normalized moment generating function is
\[
 \sum_{d\ge0}\binom{d+2}{2}\mu_d\,s^d
 =
 \sum_i\frac{\det(p_i,p_{i+1})/2}
 {(1-s\ell_i)(1-s\ell_{i+1})}.
\]
The common denominator is \(\prod_i(1-s\ell_i)\) and the numerator has degree at most three. Indeed, the nominal degree-four coefficient is proportional to \(\sum_i\det(p_i,p_{i+1})/(\ell_i\ell_{i+1})\); in projection and complementary coordinates each summand is a common constant times the difference of successive complementary-coordinate ratios. It telescopes, initially when all \(\ell_i\ne0\), and hence identically by polynomial continuation. Repeated and zero projection levels are allowed in the identity. Thus identical projected multisets fix the denominator, and the first four moments fix the numerator. Therefore \(P_t\)'s complete moment sequences along \(x\) and \(y\) agree. By polynomial test density on the common compact projected support, these two X-ray measures, and hence their width profiles almost everywhere, agree. The profiles also agree pointwise: continuous interior widths and one-sided interior limits recover the exact support chord at each extreme level for a convex polygon.

Reflecting \(P_t\) across \(x=y\) exchanges the \(x,y\) profiles, so it preserves them here. It fixes the normal \(x+y\) and acts isometrically on its chords, so also preserves that full profile. This proves exact equality of all three X-rays for \(P_t,Q_t\). Any triple of distinct projective normal lines can be sent to the displayed triple by an invertible linear change of shape coordinates; fixed-direction profile equality is preserved by that affine map.

The earlier finite-moment derivative theorem classified the exceptional three-view grids generally. This explicit construction treats exactly the diagonal noncentral \(u=v\) symmetry line. It does not assert exact ambiguity at the other exceptional grid lines, or imply any failure for four measured directions.
