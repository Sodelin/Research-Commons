# Exact degree-four tangent rank at normalized regular polygon references

## Statements and scope

Let \(P\) be a regular \(N\)-gon with \(N\ge5\). The full normalized mixed-degree-four map has vertex derivative rank
\[
\operatorname{rank} D\overline M_{\le4}(P)=
\begin{cases}
2N-1,&N=5,6,7,\\
13,&N\ge8.
\end{cases}
\]
Any five distinct fixed unoriented normal directions (angles modulo π) interpolate this complete mixed menu degree by degree. Its exact global fiber among at-most-\(N\) polygons is the rotation orbit, by the [separate degree-four theorem](sharp-normalized-degree-four.md). Two additional degree-\(N\) scalar directions with phase difference not a multiple of \(\pi\) in the \(N\)-th harmonic fix the orientation globally. For \(N=5,6,7\) they also give unrestricted local pairwise Lipschitz stability. For \(N\ge8\) two scalar rows cannot give local Lipschitz (rank at most 15); they instead give sharp pointwise Hölder exponent \(1/2\) at \(P\). Without the orientation scalars, the pointwise estimate to the orbit has sharp exponent 1 for \(N=5,6,7\) and \(1/2\) for \(N\ge8\). There is no all-\(N\) Lipschitz claim for the degree-four baseline.

## Fourier edge rows

Scale to circumradius one and center at the origin. Set \(h=2\pi/N\), \(\zeta=e^{ih}\), \(c=\cos(h/2)\), \(s=\sin(h/2)\). Write real vertex radial/tangential velocities by
\[
\dot z_i=\zeta^i(v_i+\mathrm i w_i).
\]
On edge \(i\) from \(z_i\) to \(z_{i+1}\) use the coordinate \(u\in[-1,1]\), so that \(z=\zeta^i e^{ih/2}(c+\mathrm i s u)\), the line element is \(s\,du\), and the outward normal is \(\zeta^i e^{ih/2}\). The normal speed at its first endpoint is \(c v_i+s w_i\) and at its second is \(c v_{i+1}-s w_{i+1}\), interpolated affinely along the edge.

For the test \(z^a\bar z^b\) put \(\ell=a-b\) and
\[
A_{a,b}=\int_{-1}^1(c+\mathrm i s u)^a(c-\mathrm i s u)^b\,du,\quad
B_{a,b}=\int_{-1}^1 u(c+\mathrm i s u)^a(c-\mathrm i s u)^b\,du.
\]
Then \(A_{a,b}\) is real and \(B_{a,b}\) is pure imaginary. Integrating normal speed along each edge and collecting the two adjacent edge contributions at each vertex shows that the raw derivative row is supported only on the two Fourier sums \(\sum_i\zeta^{i\ell}v_i\), \(\sum_i\zeta^{i\ell}w_i\), with respective coefficients
\[
sc[\cos(\ell h/2)A_{a,b}-\mathrm i\sin(\ell h/2)B_{a,b}],\qquad
s^2[\mathrm i\sin(\ell h/2)A_{a,b}-\cos(\ell h/2)B_{a,b}].
\]
For example the radial row adds the left endpoint contribution on edge \(i\), with factors \(e^{\mathrm i\ell h/2}(A-B)/2\), and the right endpoint contribution on edge \(i-1\), with \(e^{-\mathrm i\ell h/2}(A+B)/2\). The tangential row is their difference with an additional factor \(s/c\). The resulting linear transformation of the pair \((A,B)\) has determinant \(-s^3c\ne0\). When frequencies differ by \(N\), their cosine/sine factors change by an overall sign only, so their independence within an aliased Fourier block is still the independence of their \((A,B)\) pairs.

For \(\ell\ne0\) and total degree at most four, the reference bulk moment is zero by rotation, so probability normalization simply rescales its derivative. For \(\ell=0\), all radial tests see just the mean \(v\) and no mean \(w\); the normalized second radial moment sees scale with nonzero derivative. Thus the zero block has real rank one, not two, even though both second and fourth radial scalars are present.

## Nonzero blocks and small aliases

For \(\ell=1\) the degree 1 and 3 pairs respectively are
\[
(2c,\,2\mathrm i s/3),\qquad
(2c(c^2+s^2/3),\,2\mathrm i s(c^2/3+s^2/5)).
\]
Their determinant is \(4\mathrm i c s^3(4/45)\ne0\). For \(\ell=2\) the degree 2 and 4 pairs are
\[
(2(c^2-s^2/3),\,4\mathrm i c s/3),\qquad
(2(c^4-s^4/5),\,4\mathrm i c s(c^2/3+s^2/5)).
\]
Their determinant is \(8\mathrm i c^3s^3(4/45)\ne0\). Negative frequencies are complex conjugates. Each of these two conjugate blocks therefore has four real ranks.

For pure positive frequencies 3 and 4, the respective pairs are
\[
(A_3,B_3)=(2(c^3-cs^2),\,2\mathrm i(c^2s-s^3/5)),\qquad
(A_4,B_4)=(2(c^4-2c^2s^2+s^4/5),\,8\mathrm i cs(c^2/3-s^2/5)).
\]
For \(N\ge6\) each \(A\) is positive and each \(B/\mathrm i>0\) (use \(s^2/c^2\le1/3\)); only the \(3\)-case is needed at \(N=6\) independently. Count residues modulo \(N\):
- \(N=5\): frequencies 3,4 alias the already complete \(-2,-1\) blocks. Rank \(1+4+4=9\).
- \(N=6\): frequency 4 aliases \(-2\). Frequency 3 is self-conjugate; \(\cos(\ell h/2)=0,\sin(\ell h/2)=1\), so its radial coefficient is nonzero real and its tangential coefficient is nonzero imaginary. One complex row thus gives two real ranks on its two real variables. Total 11.
- \(N=7\): frequencies 3 and \(-4\) alias; their \(A\)'s have the same positive sign and their \(B/\mathrm i\)'s opposite signs, making the pairs independent (the overall phase sign change does not matter). This conjugate block gives four real ranks. Total 13.
- \(N=8\): frequency 3 is an ordinary conjugate pair with just one complex row on each, contributing two real ranks. Frequency 4 is self-conjugate and gives two distinct real ranks as for \(N=6\). Total 13.
- \(N\ge9\): frequencies 3 and 4 are distinct ordinary conjugate pairs, each with one nonzero complex row, so each gives two real ranks. Higher Fourier modes are invisible. Total 13.

This counts real derivatives of real moment data because taking real and imaginary parts of the monomials \(z^a\bar z^b\) is an invertible real change of basis of the polynomial tests, with one representative of each conjugate pair.

## Stability consequences

For \(N=5,6,7\), only the rotation tangent remains. The two degree-\(N\) phase measurements are sinusoidal along the rotation orbit with independent cosine/sine phases, so have nonzero derivative on the rotation tangent and identify the orientation globally. The augmented derivative is injective. Adding a local phase coordinate to \(2N-1\) independent degree-four rows also gives a local chart; setting the degree-four coordinates to their reference values maps to the nearby rotation segment. This proves linear pointwise orbit-distance control by degree-four residuals.

For \(N\ge8\), the degree-four nullspace has a vector transverse to the rotation orbit. Along a straight vertex perturbation with this tangent the residual is \(O(t^2)\), but distance to the orbit is \(\Omega(|t|)\) by the local strict-vertex chart and transversality to a smooth circle. Hence an orbit-distance exponent above \(1/2\) is impossible. For the matching upper bound, center and fix scale by the measured first and second moments; their small residuals cause only a linear vertex perturbation. At the resulting centered regular neighborhood the radial-ratio strict local quadratic lower bound in the [companion ratio note](https://github.com/Sodelin/Research-Commons/blob/ff656b1ed54b1550bffffc7e607d5cee809c7f3a/research/2026-12-10-proofbridge-normalized-regular-fiber-and-mixed-pumps/radial-ratio.md) controls squared distance to the orbit by the ratio residual, itself bounded by the degree-four residual. Here the nondegenerate quadratic was proved modulo scale and rotation, and is uniform along the compact orbit. This gives the \(1/2\) pointwise estimate. It also applies to all sufficiently small degree-four residuals among at-most-\(N\) bodies: their \(\mathbb E|Z|^2\) is bounded, implying bounded circumradius about the centroid by homothety \(Q\mapsto(v+Q)/2\) into \(Q\) at any extreme vertex \(v\) and Jensen (\(\mathbb E|Z|^2\ge|v|^2/16\)). Their covariance stays uniformly positive; no Hausdorff limit can collapse to a segment (centered variance perpendicular to that segment would tend to zero). Compactness and moment continuity for positive-area limits therefore put every small-residual candidate near the regular orbit by exact fiber uniqueness. At large residual a bounded shape class gives the usual compact-gap extension.

With the two extra phases, a nearby orbit representative has phase residual \(O(\sqrt{\delta})\) when the augmented residual is \(\delta\), by smoothness and the preceding orbit bound. The two phase rows invert the orbit orientation with a Lipschitz bound, so give the same pointwise exponent to the fixed target. For these smooth phase rows the augmented rank is at most \(13+2<2N\), yielding a nonzero full derivative null vector and ruling out a better pointwise exponent by the same linear-displacement/quadratic-data argument.

In fact the minimum number of added calibrated scalar moments for **both** global identification and local Lipschitz, with the degree-four baseline at a regular reference, is \(\max(2,2N-13)\) for \(N\ge5\) (for \(N=5,6\) the maximum still correctly gives 2). The derivative nullity is a lower bound, and one smooth scalar cannot isolate an orbit point globally and be locally injective there, by the rotation-circle extremum argument. The calibrated dimension theorem applies with global alias dimension one. Generic degree-\(N\) shifted scalars suffice at that count: the degree-\(N\) edge-product tangent lemma spans the kernel dual, and any distinct orbit points differ already in some degree-\(N\) projection moment by the nonzero pure complex phase. This is a calibration statement at known regular reference, not a globally uniform predetermined choice.

Analytic proof, not Lean-compiled.
