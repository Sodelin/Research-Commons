# Three linear moment summaries identify an oriented regular polygon

For every \(N\ge3\) and fixed regular reference polygon \(P\), there is a polynomial \(H(x,y)\) such that only three **linear scalars** are needed to identify the oriented \(P\) globally among positive-area convex polygons with at most \(N\) vertices: the two centroid coordinates, and \(\mathbb E_Q H\). They have a global-small-residual pointwise Hausdorff estimate \(O(\sqrt\delta)\), with exponent sharp for this menu. These are compressed summaries, not three actual rays: the polynomial may involve mixed moments and may require a larger menu to synthesize from directional powers. An [independent winding obstruction](two-summary-winding-obstruction.md) proves the count is sharp for N≥4 even among arbitrary continuous scalar expectations.

## A quadratic coercive shape-and-scale certificate

Translate the reference to zero. Let \(\mu_*=\mathbb E_P|z|^2\), \(K_N\) be its radial ratio, and define on centered competitors
\[
A(Q)=\mathbb E_Q|z|^4-2K_N\mu_*\mathbb E_Q|z|^2+K_N\mu_*^2
     =(K(Q)-K_N)\mu(Q)^2+K_N(\mu(Q)-\mu_*)^2 .
\]
By the companion unrestricted radial theorems for [N=3,4](https://github.com/Sodelin/Research-Commons/blob/1bc0685494b4ad2e9db8f6f23436a3cbbe60127d/research/2026-12-10-proofbridge-unrestricted-radial-even-windings-and-6555/radial-triangles-quadrilaterals.md), [N=5](https://github.com/Sodelin/Research-Commons/blob/1bc0685494b4ad2e9db8f6f23436a3cbbe60127d/research/2026-12-10-proofbridge-unrestricted-radial-even-windings-and-6555/radial-pentagon.md), and [N≥6](https://github.com/Sodelin/Research-Commons/blob/1bc0685494b4ad2e9db8f6f23436a3cbbe60127d/research/2026-12-10-proofbridge-unrestricted-radial-even-windings-and-6555/radial-N6-plus.md), \(A\ge0\), with zero set precisely the rotation orbit of this sized reference. Its companion quantitative estimates imply that whenever \(A\) is sufficiently small,
\[
A(Q)\ge c\,\operatorname{dist}_H(Q,\operatorname{Rot} P)^2 .
\]
Indeed \(A\to0\) forces \(\mu\to\mu_*>0\) and \(K\to K_N\), and the radial ratio proof gives global square-root orbit error. Near the rotation orbit, label the \(N\) vertices cyclically and use smooth local coordinates \((t,\xi)\), where \(t\) is rotation and \(\xi\) transversely measures shape and size. These coordinates may be chosen in the centered submanifold, since centroid derivative onto \(\mathbb R^2\) is onto by translations. Chart geometry and the normal fan imply \(A\ge c'\|\xi\|^2\): vertex distances and Hausdorff distance are locally equivalent at a strict polygon. For the reverse bound, use two independent exposed normals in the interior of each reference vertex's normal cone, where the matched vertex remains the maximizer.

## An orientation test with vanishing first derivative

Write the regular supports as \(\ell_i(z)=a-n_i\cdot z\) for its apothem \(a>0\) and equally spaced side normals, and set \(G(z)=\prod_{i=1}^N\ell_i(z)\). Since \(G\) vanishes on every boundary edge,
\[
D(\mathbb E_QG)|_{P}=-(\mathbb E_PG/|P|)\,D|Q||_P .
\]
This is the moving-boundary derivative including probability normalization. Also \(D\mu|_P=(\mu_*/|P|)D|Q||_P\) for the raw polar second about the reference centroid: both covectors on vertex perturbations are invariant under the reference dihedral group. Cyclic symmetry makes their vertex gradients equal up to corresponding rotations, and reflections at each vertex make the gradients radial. Therefore the invariant covector space is one-dimensional, and dilation gives the proportionality displayed.

Thus \(B_0(Q)=s\,\mathbb E_Q[G+(\mathbb E_PG/\mu_*)|z|^2]\), minus its value at \(P\), has zero derivative at \(P\), for either sign \(s\). On the rotation orbit its only possible nonconstant phase is harmonic \(N\), because the polynomial has degree \(N\) and invariance under the reference \(N\)-fold rotation. The coefficient of that harmonic is nonzero: the leading homogeneous product of the \(N\) linear forms has a nonzero pure complex term \(z^N\), and the regular polygon's normalized \(\mathbb E z^N\) is \(2 R^N e^{iN\theta_*}/[(N+1)(N+2)]\) by the centroid fan formula. Reflection and the zero derivative at \(P\) make this phase a cosine with extremum at \(P\). Select \(s\) so \(B_0(\operatorname{Rot}_{t}P)=b(1-\cos Nt)\), \(b>0\).

Make the orientation test coercive at large size: choose \(2m>N\) even degree (i.e. integer \(m>N/2\)), and set
\[
B_1(Q)=\mathbb E_Q|z|^{2m}-c_m\mathbb E_Q|z|^2-\text{its value at }P,\qquad
c_m=m\,\mathbb E_P|z|^{2m}/\mu_* .
\]
This has derivative zero at \(P\) by the same invariant-covector argument and dilation, and vanishes on the whole rotation orbit. Put \(B=B_0+B_1\). The centered marginal support estimate \(\sup_Q|z|\le C\sqrt{\mu(Q)}\) follows from the tent width bound applied to any normal, so \(B_0=O(1+\mu^{N/2}+\mu)\), while Jensen gives \(B_1\ge \mu^m-c_m\mu-O(1)\). Consequently \(B\ge0\) at all sufficiently large \(\mu\), and is bounded below at the remaining sizes.

## Combining the tests

Choose sufficiently small fixed \(\epsilon>0\). Near \(P\), \(DB(P)=0\) and smoothness give
\[
A(Q)+\epsilon B(Q)\ge
c'\|\xi\|^2+\epsilon\bigl(c''t^2-C|t|\|\xi\|-C\|\xi\|^2\bigr)
\ge c_0(\|\xi\|^2+t^2)>0
\]
except at \(P\), by Cauchy and small \(\epsilon\). In the first inequality use \(B(t,0)=b(1-\cos Nt)\) and \(D_\xi B(t,0)=O(|t|)\). Away from \(P\) but near the reference orbit, \(B\) is uniformly strictly positive on each closed angular sector separated from the target, so remains positive on a sufficiently small tube there. Outside that tube the global radial stability theorem gives a uniform lower bound on \(A\) at bounded sizes; the bounded negative part of \(B\) is dominated by choosing \(\epsilon\) smaller. At arbitrarily large sizes \(B\ge0\), so no competitor is introduced. Thus \(A+\epsilon B\) has unique global minimum zero at oriented \(P\), and the inequalities give a uniform positive gap off each sufficiently small neighborhood.

The combination is a single polynomial expectation including known constants. The two centroid rows fix the previously assumed origin. With first-moment errors \(O(\delta)\), centers are bounded and the same highest radial term in the displayed polynomial dominates at large size; hence observed bounded third summary forces a uniform radius bound by the marginal width estimate. Translating to the measured centroid therefore changes the polynomial summary by \(O(\delta)\), uniformly. Applying the centered coercivity proves the advertised square-root bound. On the rotation orbit the aggregate residual is \(\epsilon b(1-\cos Nt)\asymp t^2\) while Hausdorff error is of order \(|t|\), so the exponent is sharp and this menu is not pairwise injective near \(P\).

This theorem does not use reconstruction of all moments in its degree range. It instead compresses actual mixed moment information into one reference-dependent linear test, and is independent from the sharp direction count of the finite ordinary ray menus.
