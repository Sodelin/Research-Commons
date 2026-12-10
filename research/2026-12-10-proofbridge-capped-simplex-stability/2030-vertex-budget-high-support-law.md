# Exact high-support exponent for every vertex budget

Let a positive-volume competitor polytope have at most \(N\ge d+1\) vertices in the calibrated simplex moment problem, with residual \(\delta\) through degree three. On **every** partition block branch, including the full reference, the sharp exponent for each measured high-support error is
\[
|\max_Q x_i-1|\lesssim_{d,N}\delta^{1/\min(d,N-d)}.
\]
No volume floor or high-support data. More finely, along a sequence where exactly \(r<d\) competitor vertices converge in the whitened limit to the unique i-apex, the measured support shortfall is \(O(\delta^{1/r})\). This supersedes the elementary one-extra-vertex calculation; it does not claim the same exponent for the full Hausdorff distance.

## Projection spline on a single interval

For a uniform \(d\)-simplex with distinct vertex heights \(a_0,\ldots,a_d\), its projected probability density is
\[
f(t)=d\sum_j\frac{(a_j-t)_+^{d-1}}{\prod_{\ell\ne j}(a_j-a_\ell)}.
\]
One proof uses the barycentric moment formula \( \mathbb E X^k=k!d!h_k(a)/(d+k)!\). For the Lagrange denominators \(D_j=\prod_{\ell\ne j}(a_j-a_\ell)\), partial fractions of the complete-homogeneous generating function give \(\sum_j a_j^{d+k}/D_j=h_k(a)\) and \(\sum_j a_j^s/D_j=0\) for \(s<d\). Hence the actual Laplace transform at positive \(z\) is \(d!\,z^{-d}\sum_j e^{z a_j}/D_j\). The displayed spline vanishes to the left of every vertex by those low-power identities and trivially to their right. Each truncated power has Laplace transform \((d-1)!\,z^{-d}e^{z a_j}\) for \(z>0\), proving the density identity by uniqueness on bounded support. A triangulation of a polytope with its own vertices gives the corresponding form as a volume-weighted sum.

## Upper

The scalar cone fit already yields the bound \(O(\delta^{1/d})\), so assume \(s=N-d<d\). Argue by contradiction along a sequence. Whiten the competitors; their bounded diameters and fixed identity covariance give a full-dimensional subsequential limit. Using the bounded number of vertices, pass to convergent vertex lists of fixed length, and to a convergent calibrated affine height map (with nonzero limiting gradient). The exact limit marginal is the reference cone, so the limiting body is a pyramid in that direction, with unique apex at height 1 and a full \((d-1)\)-dimensional base at height 0. Therefore at least \(d\) vertex indices have base limits, and the number \(r\) of indices converging to the apex is at most \(N-d=s\). All other limiting heights are strictly below 1; they need not all be 0.

For each competitor one can assume the scalar heights of its distinct vertices are all distinct: perturb the affine height function by a generic arbitrarily small linear change in whitened coordinates. Choose its error in every height and measured moment \(o(\delta)\), possible by uniform boundedness and avoidance of finitely many hyperplanes. This leaves the limiting vertex count \(r\) unchanged and will not affect the support estimate. The one-ray fitted cone and moment error estimates apply to this perturbed scalar marginal as usual.

Now pick a fixed interior test interval lying strictly above every limiting non-apex vertex height and below 1, which is possible on the selected subsequence. Let \(a_1,\ldots,a_r\) denote the actual heights of the \(r\) apex-cluster vertices. On the test interval the triangulated spline has the polynomial representation
\[
f(t)=\sum_{j=1}^r c_j(a_j-t)^{d-1},
\]
where coefficients may have either sign or large magnitudes and some may be zero. The fitted scalar cone on this interval is \(c_\delta(B-t)^{d-1}\), with \(c_\delta\) bounded above and away from zero, \(B=1+O(\delta)\), actual high support \(b\le B\), and uniform interior error \(O(\delta)\). Polynomial coefficient comparison on the fixed test interval, with \(d\) fixed, gives
\[
\left|\sum_{j=1}^r c_j a_j^\ell-c_\delta B^\ell\right|
\lesssim \delta,\qquad 0\le\ell\le d-1.
\]
No separate bound on the spline coefficients is required: expand the two degree-\((d-1)\) polynomials in powers of \(t\).

Use the monic annihilator \(P(z)=\prod_{j=1}^r(z-a_j)\), whose coefficients remain bounded and whose degree is \(\le d-1\). Applying the last moment comparison to \(P\) gives \(c_\delta |P(B)|\lesssim\delta\). Since every root is at most \(b\le B\),
\[
(B-b)^r\le P(B)\lesssim\delta .
\]
The original support differs negligibly from the perturbed one. Thus \(1-b=O(\delta^{1/r})\) and \(b-1=O(\delta)\). Because \(r\le s\), this contradicts any failure of the claimed \(s\)-exponent bound. Subsequence-dependent test-interval constants are legitimate in this uniform-by-contradiction proof.

## Sharpness at every cap

Put \(s_0=\min(d,N-d)\). In the original \(d\)-simplex, choose one high vertex \(e_i\) and \(s_0\) of its incident edges to distinct low vertices. Cut through the points at ratio \(t\) along these edges and through the other \(d-s_0\) low vertices. This removes a simplex of volume fraction \(t^{s_0}\), by scaling those edge vectors from \(e_i\), and replaces \(e_i\) by the \(s_0\) new edge points, giving \(d+s_0\le N\) vertices. In particular the measured high support is exactly \(1-t\). The deleted simplex has \(s_0+1\) heights tending to one and \(d-s_0\) low zeros; its normalized mean tends to \((s_0+1)/(d+1)>1/(d+1)\). Thus the i-mean residual is \(\Theta(t^{s_0})\) and all measured moment errors are \(O(t^{s_0})\).

On a chosen proper branch, take \(i\) a representative and push forward by the previously used invertible copying perturbation on nonrepresentative rows of size \(o(t^{s_0})\), keeping representatives unchanged. The vertex count is unchanged, the same high shortfall and moment order hold, and the positive-volume polytope tends to that branch. For the full branch use the source cut directly. This proves sharpness.

The high law combines with the unconditional low-vertex and proper-outer estimates to give \(O(\delta^{1/\max(m+1,\min(d,N-d))})\) for proper-branch full distance, but that combination need not be sharp when the cap excludes its separate low-cut witness. No claim is made here about the full capped modulus.
