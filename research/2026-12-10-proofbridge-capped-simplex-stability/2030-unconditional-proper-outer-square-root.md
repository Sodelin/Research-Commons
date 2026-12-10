# Proper block outer recovery is unconditionally sharp at square-root scale

In the calibrated simplex moment problem, on any proper partition block branch \(m<d\), the outward directed distance obeys
\[
\sup_{q\in Q}\operatorname{dist}(q,S_\pi)=O(\sqrt\delta)
\]
with **no high-support data, vertex cap, floor, or angular restriction**. The matching exact-high affine witnesses already attain \(\sqrt\delta\), even in the representative sum when \(m\ge2\). The single-block upper is immediate from copy thickness and scalar support endpoints; the proof below treats \(2\le m<d\). It is not asserted for the full-dimensional reference branch \(m=d\).

The proof replaces exact projective fiber nesting by approximate \(L^1\) invariance under translations around **virtual** high apices, then upgrades average fiber-volume constancy to pointwise constancy by concavity.

## 1. Virtual cones: interior volume matching and accurate virtual apices

Whiten the competitor as in the other block proofs. Its diameter is bounded, its inball is uniformly positive, the representative coordinate gradients are bounded, and the representative projection converges to the standard \(m\)-simplex. In particular the linear representative map has uniformly bounded right inverse: a nearly null direction in the transpose would force small projected width, impossible in the simplex limit.

For each representative \(i\), construct a virtual i-cone \(C_i\) using the fixed-section \(L^1\) argument of the three-block noisy theorem. Choose fixed comparison levels \(a<b<1\), with \(a\) as close to one as required for the finite list of interior bands below. Its virtual apex \(v_i\) has \(x_i(v_i)=B_i=1+O(\delta)\), \(C_{i,a}=K_{i,a}\), and \(|C_{i,b}\triangle K_{i,b}|=O(\sqrt\delta)\) by the quantitative Brunn–Minkowski result at the two fixed sections and their midpoint. The union-before-Brunn–Minkowski argument gives
\[
|K_{i,t}\triangle C_{i,t}|\lesssim \sqrt\delta+\delta/t^2
\]
at \(t<a\) in the fitted interval, uniformly where \(a-t\) stays bounded below. In particular the ambient volume of \(Q\triangle C_i\) restricted to any fixed interior i-band below \(a\) is \(O(\sqrt\delta)\). All model apex positions are bounded. The prior comparison to an actual high point gives \(\|v_i-p_i\|=O(\sqrt\delta+\tau_i)\), used here **only for qualitative convergence**, since even the unmeasured actual support errors tend to zero. Thus \(x_j(v_i)\to0\) for distinct representatives.

In fact for distinct representatives
\[
x_j(v_i)=O(\sqrt\delta) \tag{1}
\]
independently of the true high-support deficit. Suppose along a sequence that \(h=|x_j(v_i)|\gg\sqrt\delta\); then \(h\to0\). Fix a small i-band about a positive height \(u_0\), strictly inside \((0,a)\), with room for fixed small affine expansions and contractions toward \(v_i\) that stay in \((0,a)\). For each \(r=x_j\in[\zeta h,2\zeta h]\), with \(\zeta>0\) a small fixed constant, the virtual j-section \(C_{j,r}\) has a uniform volume in that i-band. Indeed in \(K_{j,a}=C_{j,a}\) take a point with i-coordinate \((1-a)u_0\), possible by the interior of the limiting representative projection, and send it along its virtual j-ray to level \(r\). Its i-coordinate tends to \(u_0\) since \(x_i(v_j)\to0\), and a fixed small part of the uniform model inball yields positive sectional volume inside the band. The actual j-section loses at most \(O(\sqrt\delta+\delta/h^2)=o(1)\). Integrating over r gives ambient volume \(\gtrsim h\) in \(Q\) with i in the chosen fixed band and j in this low band. Discard those not in \(C_i\) at cost \(O(\sqrt\delta)=o(h)\).

If \(x_j(v_i)=+h\), send the remainder by a small fixed homothety **away** from \(v_i\); if it is \(-h\), send it by a small fixed homothety **toward** \(v_i\). Take the homothety ratio respectively \(1+c\) or \(1-c\), with \(c>0\) fixed small, and take \(\zeta\ll c\). The image remains in the i-model cone and in another fixed i-band strictly below \(a\). Its j-coordinate is at most \(-c'h\), by the affine coordinate formula, and its full volume remains \(\gtrsim h\). This lies outside \(Q\) by the global scalar low floor \(-O(\sqrt\delta)\), contradicting the \(O(\sqrt\delta)\) volume of \(C_i\setminus Q\) in that band. This proves (1).

## 2. Projective translations preserve fiber volume up to \(O(\sqrt\delta)\)

Choose a bounded whitened origin point \(o\) with representative coordinates zero. Put \(A=[x(v_1)\ \cdots\ x(v_m)]=I+O(\sqrt\delta)\) and let \(B\) have columns \(v_i-o\). With \(E\) the kernel of the linear representative map, write uniquely
\[
q=o+z+B w,\quad z\in E,\quad w=A^{-1}x(q),\qquad H'=\sum_i w_i .
\]
The linear chart and its inverse are uniformly bounded. For \(H'<1\) use
\[
\Phi(u,y)=o+\frac{y+B u}{1+\sum u_i},\qquad
u=w/(1-H'),\quad y=z/(1-H').
\]
For fixed bounded boxes of strictly positive \(u\), the measured heights \(x_i(\Phi(u,y))\) lie in compact interior bands independently of \(y\), and the chart Jacobian is bounded above and away from zero (its scalar factor is \((1+\sum u_i)^{-d-1}\)). Choose the earlier \(a,b\) so all these bands are below \(a\), with fixed margins; the boxes needed below are fixed dimension-dependent boxes containing bounded \(u^-\) and all \(u'\) generated in §3. Write \(Y(u)=\{y:\Phi(u,y)\in Q\}\) and \(V(u)=|Y(u)|_E\).

Changing one coordinate \(u_i\) while fixing all others and \(y\) moves along a fixed ray of \(v_i\). Hence membership in the virtual **cone** \(C_i\) is invariant for that pair of chart points (both heights are in its fitted interval). For any one-coordinate shift \(t e_i\) whose endpoints lie in a fixed positive box, if only one of \(\Phi(u,y),\Phi(u+t e_i,y)\) is in \(Q\), then at least one belongs to \(Q\triangle C_i\). By change of variables and the uniform chart Jacobian, integration over such \(u\) gives
\[
\int |Y(u+t e_i)\triangle Y(u)|_E\,du\le C\sqrt\delta .
\]
The constant is uniform over fixed bounded boxes and all shifts keeping their endpoints there. Telescoping coordinatewise gives the same bound on \(\int |V(u+t)-V(u)|\,du\) for a vector shift, with all endpoints in a fixed box (the intermediary coordinatewise points stay in that box). Integrating over all shifts in the difference of a fixed positive rectangle with itself yields
\[
\int_U\int_U |V(u)-V(u')|\,du\,du'\lesssim \sqrt\delta. \tag{2}
\]

The fibers have uniformly bounded volumes and a uniform positive lower bound throughout any such rectangle: their projected points \(A u/(1+\sum u_i)\) stay a fixed distance inside the limiting simplex. A small convex combination of a uniform whitened inball and a point with a slightly adjusted projection gives a uniform transverse inball at each target projection. The projective image of \(Q\cap\{H'<1\}\) is convex (the positive-denominator map takes segments to segments with adjusted positive weights), so \(f(u)=V(u)^{1/(d-m)}\) is concave by Brunn–Minkowski. The uniform lower/upper volumes allow passing (2) to \(f\), giving \(L^1\) deviation from its rectangle mean \(O(\sqrt\delta)\). Concavity upgrades this to uniform deviation \(O(\sqrt\delta)\) on any smaller concentric rectangle. For a point there, Jensen on a fixed-radius surrounding ball gives the lower bound by its average. For the upper bound integrate the concavity inequality at midpoints between the point and that ball; the midpoint ball and original ball both have averages within \(O(\sqrt\delta)\) of the rectangle mean. Consequently \(V(u)\) differs by only \(O(\sqrt\delta)\) between any two \(u\) in the smaller rectangle.

## 3. A genuine outward point would dilate the projective fiber

Suppose \(p\in Q\) has \(H'(p)=1+h'\), \(h'>0\). Block localization gives \(h'=o(1)\) and its \(w\)-coordinates are bounded and bounded below by \(-o(1)\). Fix \(u^-=(1,\ldots,1)\), \(r_0=1/(1+m)\), and mix each point of \(Y(u^-)\) toward \(p\) at a fixed weight \(\lambda\in(0,1)\), e.g. \(1/4\). The mixed point lies in \(Q\) and has \(1-H'=r=(1-\lambda)r_0-\lambda h'>0\). Its projective coordinates satisfy
\[
u'=\frac{(1-\lambda)r_0u^-+\lambda w(p)}r,\qquad
y'=\frac{(1-\lambda)r_0}{r}y+\frac{\lambda}{r}z(p).
\]
The \(u'\) coordinate is independent of \(y\), positive and uniformly bounded away from zero and infinity for small residual, so it lies with \(u^-\) in the fixed smaller rectangle from §2. The fiber \(Y(u')\) contains an affine dilation of \(Y(u^-)\) by factor \(1+c h'+O(h'^2)\). Since \(d-m>0\), its volume is larger by at least \(c'h'\). The uniform fiber comparison then forces \(h'=O(\sqrt\delta)\). Thus \(H'\le1+O(\sqrt\delta)\) on \(Q\).

Finally \(A=I+O(\sqrt\delta)\), so the original representative sum obeys the same upper bound. Together with the coordinate lower floors and within-block copy thickness this yields the outward claim. The already frozen exact-high affine simplex family makes the outward scale sharp, a fortiori without high-support restrictions.
