# Unrestricted regular N-gon radial-ratio theorem for N≥6

For every \(N\ge6\), the scale-free ratio \(K(Q)=\mathbb E_Q|Z-\bar Z|^4/(\mathbb E_Q|Z-\bar Z|^2)^2\) of a positive-area convex polygon with at most \(N\) vertices is minimized uniquely by the regular \(N\)-gon up to similarity. **No covariance, skewness, or fourth tensor isotropy assumption is needed.** This strengthens the preceding three-ray isotropic theorem, and for \(N\ge6\) only the two radial contractions, not scalar covariance, are needed to identify the reference orbit. The exact \(N=5\) unrestricted theorem is not asserted here.

## 1. An elementary marginal kurtosis bound

A unimodal compact density with mode \(a\) is a mixture of uniform laws on intervals with an endpoint at \(a\): take layer-cake superlevel intervals containing the mode and split each at \(a\) proportionally to length. Thus its random variable is \(X=a+UZ\), \(U\) uniform on \([0,1]\) independent of \(Z\). Standardize to \(\mathbb E X=0\), \(\mathbb E X^2=1\). Then \(\mathbb E Z=-2a\), \(\mathbb E Z^2=3(1+a^2)\), and completing a square yields
\[
\mathbb E X^4=\frac15\mathbb E\big(Z^2+\tfrac52aZ\big)^2+\frac94a^2-\frac34a^4
\ \ge\ \frac95-\frac3{20}a^2+\frac1{20}a^4\ \ge\ \frac{27}{16}.
\]
The first inequality is Jensen and the second is a quadratic minimization in \(a^2\). The polygon's uniform planar marginals are concave and hence unimodal.

## 2. Low radial ratio rules out deep flattening

Center and scale to \(2\mu=1\), \(\mu=\mathbb E_Q|Z|^2\). Let \(s_0\) be the squared distance to the closest supporting line. It also equals the minimum of the squared radial function \(S=\rho^2\): a centered disk of radius \(r\) is contained precisely when all support distances are at least \(r\). As in the earlier proof, the marginal tent estimate implies that the variance in the closest normal is at most \(s_0/2\). Hence the transverse variance is at least \((1-s_0)/2\), and the univariate fourth bound gives
\[
K(Q)\ge\frac{27}{16}(1-s_0)^2 .
\]
If \(s_0\le1/10\), this is at least \(2187/1600\), strictly greater than \(K_6=168/125\) and also greater than \(K_5<509/375\).

If \(1/10\le s_0\le1/3\), then on the angular sector \(|\theta|\le\pi/4\) about the closest support normal we have \(1/10\le S\le s_0\sec^2\theta\le2/3\). The function \(s(1-s)^2\) is at least \(2/27\) on \([1/10,2/3]\) by its single interior maximum. Thus, from the polar identity,
\[
\frac34K(Q)-1
=\frac{\mathbb E_\theta[S(S-1)^2]}{\mathbb E_\theta[S]}
\ge\frac14\frac2{27}=\frac1{54}>\frac9{500};
\qquad \mathbb E_\theta[S]\le1.
\]
This again exceeds the excess of every regular \(N\ge5\) polygon. These two exclusions have strict margins. In particular any competitor near the regular ratio for \(N\ge5\) has \(S>1/3\) throughout, without covariance assumptions.

## 3. Complete the N≥6 comparison

Now the companion cap estimate applies unchanged: if a support distance squared is at most \(u=677/1000\) in these normalized units, then
\[
\frac34K(Q)-1\ \ge\ \frac8{15\pi}\sqrt u(1-u)^{5/2}\ >\ \frac1{125}
\]
by the same exact integer check. This exceeds the regular excess for every \(N\ge6\). Thus for \(K(Q)\le K_N\), and in fact for all sufficiently small fixed departures above it, \(Q\) contains the disk of squared radius \(b\mu\) in original units, \(b=677/500\). Apply the same-area clipped Fejes Tóth comparison and the quadratic moment minimum as before:
\[
K(Q)-K_N \ge 2(b-K_N)D+K_N D^2,\qquad D=1-I_0/I\ge0 .
\]
Here \(b-K_N\ge1/100\); equality forces \(D=0\) and therefore regularity. The same explicit polar fan-deficit identity proves \(O_N(\sqrt{K-K_N})\) Hausdorff error after centering and matching second moment, globally for sufficiently small residual. See the companion theorem for the exact rational cap check and full fan formula, and [Gruber, (3),(7)](https://www.dmg.tuwien.ac.at/gruber/gruber_arbeiten/short1.pdf) for the moment comparisons.

## Data consequence and remaining range

For \(N\ge6\) only the centroid and polar second and fourth probability moments are required to identify the regular rotation orbit. In a three-ray menu with equally spaced normals, the two needed radial rows are a sum of the three corresponding second moments and a sum of the three fourth moments; only two independent first moments are needed for the centroid. No cross covariance channel is needed, even though it would be reconstructible.

For \(N=5\) this proof excludes any sufficiently near-regular-ratio competitor with normalized inradius squared at most \(1/3\); the analytic one-cap test above does not bridge the remaining interval from \(1/3\) to the clipping radius. The subsequent [exact unrestricted pentagon certificate](radial-pentagon.md) handles that remaining interval by a different two-cap argument; it does not follow from this single-cap proof. Analytic proof, not Lean-formalized.

The [prior three-ray cap and fan formulas](https://github.com/Sodelin/Research-Commons/blob/804fc2da18f9297c9d344882e4d7459e00ca1145/research/2026-12-10-proofbridge-three-axial-rays-odd-winding-and-6555/three-ray-global-N6-plus.md) are reused; the new flattening and monotone comparison remove that note's scalar-covariance assumption. The separate [unrestricted pentagon certificate](radial-pentagon.md) handles N=5.
