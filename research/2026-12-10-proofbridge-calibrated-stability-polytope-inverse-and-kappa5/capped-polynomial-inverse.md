# Three polynomial summaries expose any polygon at its own vertex cap

For every oriented positive-area convex polygon \(P\) with \(N\ge3\) extreme vertices, there are three calibrated **polynomial linear expectation summaries** identifying \(P\) globally among positive-area convex polygons with at most \(N\) extreme vertices: two centroid components and one polynomial expectation. They give a sharp pointwise \(O(\sqrt\delta)\) Hausdorff estimate for every sufficiently small residual, with no competitor area floor. The polynomial and constants depend on the actual target. For \(N\ge4\) this is unconditionally minimal even among arbitrary continuous tests, by the companion winding lower anchored at crossing diagonals of a four-vertex subquadrilateral. A triangle admits the separate optimal two-polynomial construction.

## 1. A nonnegative polynomial surface test

Center \(P\) at zero. Index its distinct supporting facet lines by unit normals \(n_i\), with inward forms \(\ell_i(z)=a_i-n_i\cdot z\), \(a_i>0\), and let \(G(z)=\prod_{i=1}^N\ell_i(z)\). Define the polynomial
\[
H_0(z)=(2+z\cdot\nabla)\,G(z)^2.
\]
For any competitor \(Q\) centered at zero, integrate the radial derivative:
\[
\mathbb E_Q H_0=\frac1{|Q|}\int_{S^1}\rho_Q(\theta)^2
                     G(\rho_Q(\theta)e_\theta)^2\,d\theta
                 =2\,\mathbb E_{\nu_Q}G(Y)^2\ge0.
\]
Here \(\nu_Q\) is the normalized angular endpoint law on \(\partial Q\), with weight \(\rho_Q^2/(2|Q|)\), and \(Y=\rho_Qe_\theta\). Uniform probability on \(Q\) is the law of \(\sqrt U\,Y\) with \(U\) independent uniform on \([0,1]\).

Equality means every radial endpoint belongs to the union of the \(N\) reference lines. A nonsupporting line meets the convex boundary in at most two distinct points; any line containing a boundary arc of positive length supports \(Q\). Removing those finitely many incidental contacts and using continuity shows that the boundary lies on the union of the supporting lines among the reference lines. Thus \(Q\) is a bounded intersection of a subset of the inward halfplanes: the inward orientation is fixed because zero lies in its interior. There are finitely many such candidates, all containing \(P\). Any proper candidate contains a positive-area region strictly beyond at least one of the omitted lines. Only zero-centroid candidates matter, but it is harmless to separate all of them.

## 2. A quadratic local score at the actual target

Work in the labeled strict \(N\)-vertex chart around \(P\); Hausdorff-near competitors in the cap have exactly one vertex near each exposed reference vertex. For an edge \(i\), take a fixed closed angular subarc whose rays hit an interior subsegment of that edge. For nearby charts those rays continue to hit the corresponding moving edge. If its endpoint velocities are \(\xi_i,\xi_{i+1}\), the first derivative of \(G\) at each radial endpoint on this subarc is
\[
-\prod_{j\ne i}\ell_j(z)\,
   \bigl((1-t)n_i\cdot\xi_i+t\,n_i\cdot\xi_{i+1}\bigr),
\]
where \(z\) is the reference intersection and \(t\) its affine arclength fraction. This is because the normal displacement of the line at that fraction is the corresponding affine combination of endpoint normal velocities; the radial conversion factor cancels when differentiating \(\ell_i\). The other \(\ell_j\)'s are strictly positive on the interior segment. Smoothness and compactness of each subarc justify uniform Taylor expansion. The sum of the positive weighted integrals of the squares of these linear terms is a positive definite quadratic form: vanishing on every edge forces each vertex velocity orthogonal to its two independent adjacent normals. Therefore, for small labeled perturbations within the centered cap,
\[
\mathbb E_Q H_0\ge c\,\|V(Q)-V(P)\|^2 .
\]
This needs no symmetry of \(P\). It is a pointwise statement; the scalar surface score has zero first derivative at \(P\).

## 3. Perturb to exclude every larger zero shape without moving the local minimum

For positive \(\beta_i\) large enough that \(\beta_i+n_i\cdot z\ge0\) on \(P\), set
\[
C_m(z)=\sum_{i=1}^N
 \left(\frac{\beta_i+n_i\cdot z}{\beta_i+a_i}\right)^{2m}.
\]
On \(P\) this is bounded by \(N\), independently of \(m\). On every proper zero candidate \(Q_*\) from section 1, one factor exceeds \(1+\eta\) on a positive-area set for some \(\eta>0\); hence \(\mathbb E_{Q_*}C_m\to+\infty\).

Let \(\mathcal V\) be the finite-dimensional span, on this reference vertex chart, of covectors \(D(\mathbb E_Q p)|_{P}\) for polynomials \(p\). Select finitely many fixed \(p_j\) whose covectors are a basis. The covectors for \(C_m\) are uniformly bounded, since the moving-boundary derivative uses only \(C_m\) on the reference edges and its expectation in \(P\), both bounded by \(N\); no spatial derivative of \(C_m\) is required. Express its covector in the fixed basis with coefficients \(c_{m,j}\), which consequently stay bounded. Thus
\[
B_m(z)=C_m(z)-\sum_jc_{m,j}p_j(z)
       -\mathbb E_P\left[C_m-\sum_jc_{m,j}p_j\right]
\]
has zero value and derivative at \(P\), and \(\mathbb E_{Q_*}B_m>0\) for all finitely many proper zero candidates when \(m\) is sufficiently large. Fix such an \(m\) with \(2m>\max(2N,\deg p_j)\). Its top-degree part is a sum of even powers of the reference normals, strictly positive away from zero since they span the plane. Hence \(B_m(z)\ge c_m|z|^{2m}-C_m'\).

## 4. No degenerate hidden zero, and a single global polynomial score

On any bounded centered sequence of competitors with \(\mathbb E_QH_0\to0\), pass to Hausdorff and weak endpoint-law subsequences. If the Hausdorff limit has positive area it is a zero candidate by continuity. If the limit is lower-dimensional, its affine span contains zero, and the limiting endpoint law is supported on its intersection with \(G=0\). This excludes the point limit and, on a line through zero, makes the endpoint law supported on finitely many points all bounded away from zero (none of the reference lines passes through zero). The normalized uniform probability limit is still the law of \(\sqrt U\,Y\). In its one-dimensional line coordinate, this has probability \(O(t^2)\) in \([-t,t]\). But its centered marginal law on that line is a concave interval density, by taking limits in the triangular-tent mode representation: finite noncollapsed endpoints give a tent mixture, and collapsed endpoints give a point. It is not a point and is strictly positive at its mean zero in the interior, giving probability at least \(c t\). Contradiction.

Choose fixed small \(\epsilon>0\) and measure \(H=H_0+\epsilon B_m\). Near \(P\), the local quadratic inequality and \(B_m(P)=D B_m(P)=0\) give
\[
\mathbb E_Q H\ge(c-O(\epsilon))\|V(Q)-V(P)\|^2.
\]
Near every other zero candidate \(\mathbb E_Q B_m>0\), so the perturbation is positive. On bounded supports away from the candidate neighborhoods there is a uniform positive gap for \(H_0\) by compactness and the preceding exclusion of degenerate zero limits; the bounded negative part of \(B_m\) is dominated by taking \(\epsilon\) smaller. At sufficiently large radius the expectation of \(B_m\) is positive: since \(Q\) is centered, the marginal width bound gives \(\sup_Q|z|\le C\sqrt{\mathbb E|Z|^2}\), so the pointwise coercivity and Jensen force this expectation to infinity with radius. \(H_0\) remains nonnegative. Thus \(H\) has unique global minimum zero at \(P\) among centered cap competitors, with a uniform gap outside a small reference neighborhood.

For noisy centroid rows, the positive top-degree part of the entire \(H\) also supplies raw coercivity, independently of centering, and bounds supports of competitors with bounded observations using the marginal width bound. Recenter by the \(O(\delta)\) measured mean; the polynomial expectation error changes by \(O(\delta)\) uniformly on bounded supports. Exact localization and the local positive quadratic form give the global-small-residual pointwise \(O(\sqrt\delta)\) Hausdorff estimate. The exponent is sharp for this menu: along a small centered rotation the centroid rows are constant and the aggregate has derivative zero and residual \(O(t^2)\), while the target's oriented Hausdorff change is order \(|t|\). One can see that last fact on any exposed normal interior to a vertex cone which is not radial.

No claim is made that the same polynomial perturbation works without the vertex cap; its local derivative correction uses a finite-dimensional vertex chart. The continuous gauge test supplies the different no-cap result.

For comparison, the [no-cap polynomial result](polynomial-no-cap.md) has a sharp fifth-root rate for its different score, and the [no-cap continuous gauge](continuous-gauge-inverse.md) has a cube-root rate. The [two-polynomial triangle construction](https://github.com/Sodelin/Research-Commons/blob/959b0be914fa87fb9aa07f9e52e23cc95c63cc48/research/2026-12-10-proofbridge-sharp-summaries-gap-stabilization-and-6555-closure/two-polynomial-summaries-triangle.md) is sharper in summary count within the three-vertex cap.
