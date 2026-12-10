# Three polynomial summaries for arbitrary polygon targets, without a competitor cap

For any fixed oriented positive-area convex polygon \(P\), two centroid coordinates and one calibrated polynomial expectation identify \(P\) globally among **all positive-area convex bodies**. Three continuous linear summaries were already proved minimal in this unrestricted class. The polynomial menu below has a globally valid, sharp pointwise \(O(\delta^{1/5})\) Hausdorff modulus with no area floor. This is slower than the continuous gauge menu's cube root, or the earlier cap-preserving polynomial menu's square root. The loss at corners is real for this polynomial score.

## 1. The two polynomial tests

Center \(P\) at zero, let \(\ell_i=a_i-n_i\cdot z\) be all its inward facet forms, with unit \(n_i\) and \(a_i>0\), and \(G=\prod_i\ell_i\). Define
\[
H_0=(2+z\cdot\nabla)G^2,\qquad
C_m(z)=\sum_i\left(\frac{\beta_i+n_i\cdot z}{\beta_i+a_i}\right)^{2m},\qquad
B=G^2(C_m-\lambda_m),
\]
where \(\beta_i\) ensure \(0\le\beta_i+n_i\cdot z\le\beta_i+a_i\) on \(P\), and \(\lambda_m=\mathbb E_P(G^2 C_m)/\mathbb E_P G^2\to0\) by dominated convergence, since all ratios are strictly below one in the interior. Choose \(m>N\) and \(\lambda_m<1/2\). Then \(\mathbb E_P B=0\), and \(B\ge0\) outside \(P\), there strictly positive except on the supporting lines (some dropped constraint ratio exceeds one). Pointwise on \(P\), \(|B|\le C G^2\).

For every centered positive-area convex competitor \(Q\),
\[
\mathbb E_Q H_0=|Q|^{-1}\int_{S^1}\rho_Q(\theta)^2G(\rho_Q(\theta)e_\theta)^2\,d\theta\ge0.
\]
As in the companion support-polynomial theorem, zeros are finitely many bounded intersections of subsets of the reference halfplanes, all containing \(P\), and no centered degenerate Hausdorff sequence with bounded supports can have \(H_0\)-expectation tending to zero. Briefly, the boundary endpoint law sampled with angular weight \(\rho_Q^2/(2|Q|)\) must then concentrate on \(G=0\), and the uniform probability point equals \(\sqrt U\) times this endpoint, for independent uniform \(U\). A line limit through zero intersects those fixed lines in finitely many points away from zero, so its normalized line law would have \(O(t^2)\) mass in \([-t,t]\), contrary to a centered nontrivial concave marginal density positive at zero. A point limit is excluded because \(G(0)>0\).

## 2. Preserve positivity without a vertex chart

For centered \(Q\) near \(P\), their inradii are bounded below and
\[
\int_{P\setminus Q} B_+\le C\int_{\rho_Q<\rho_P}G(\rho_Q e_\theta)^2\,d\theta
                     \le C'\int_Q H_0.
\]
Indeed along a lost radial interval \(\rho_Q\le r\le\rho_P\), each nonnegative facet factor decreasing with \(r\) is at most its value at \(\rho_Q\). An increasing factor's ratio is uniformly bounded because its initial value is at least \(a_i\) and the interval is bounded. Thus \(G(r e_\theta)^2\le C G(\rho_Qe_\theta)^2\); now integrate \(r\,dr\,d\theta\). Since the gain \(Q\setminus P\) has nonnegative \(B\), and \(\int_P B=0\), this yields for small fixed \(\varepsilon>0\)
\[
\mathbb E_Q (H_0+\varepsilon B)\ge\tfrac12\mathbb E_Q H_0
+\frac{\varepsilon}{|Q|}\int_{Q\setminus P} B\ge0.
\]
Only \(P\) can give equality; any other zero of \(H_0\) strictly contains \(P\) and has positive gain integral.

For centered bounded-support competitors away from \(P\), use the finite zero shapes and the no-degenerate-zero limit above: \(B\) is strictly positive in the expectation near each larger zero shape, and \(H_0\) has a positive uniform gap away from their neighborhoods and the neighborhood of \(P\). Since \(B\) is bounded below pointwise, decreasing \(\varepsilon\) if needed gives a positive gap there as well.

For completeness, large supports cannot introduce competitors or small-residual escape. A convex probability body whose centroid lies in a sufficiently small fixed ball has a uniformly small fraction of mass in the union of narrow strips \(|\ell_i|\le\eta\): use rays about its centroid \(c\), each carrying conditional radial distribution proportional to \(r\,dr\). The positive strip offset \(a_i-n_i\cdot c\ge a_i/2\) makes the fraction at most \(((a_i-n_i\cdot c+\eta)/(a_i-n_i\cdot c-\eta))^2-1=O_P(\eta)\) on every intersecting ray. If \(R=\sup_Q|z|\), a homothetic copy of \(Q\) of ratio \(1/4\) about a farthest point has area fraction \(1/16\) and satisfies \(|z|\ge R/2\) by projection along that point. Choose fixed \(\eta\) making strip probability at most \(1/32\). At least \(1/32\) probability has both \(|z|\ge R/2\) and \(|G(z)|\ge\eta^N\). As the normals span the plane, \(C_m(z)\ge c|z|^{2m}-C\), and the negative part of \(B\) is bounded (it can occur only inside \(P\)). Thus \(\mathbb E_Q B\ge c'R^{2m}-C'\). In the centered case \(\mathbb E H_0\ge0\) already; with small noisy mean \(c\), radial integration about \(c\) gives \(\mathbb E H_0\ge -|c|C(1+R^{2N-1})\), by moving \(c\cdot\nabla G^2\) to the remainder. Hence bounded third observation forces bounded support, even before recentering. Recentering costs \(O(\delta)\) in the polynomial score on that bounded support. The foregoing positive gaps then force Hausdorff-nearness to \(P\) for small residuals.

## 3. The sharp local fifth-power surface gap

For centered \(Q\) near \(P\), let \(d=d_H(Q,P)\). Uniform inner/outer radii imply \(d\) is comparable to \(\|\rho_Q-\rho_P\|_\infty\), and the radial functions are uniformly Lipschitz. The first comparison follows from \(Q\subset P+d\mathbb B\subset(1+d/r_0)P\) and its reverse if both contain \(r_0\mathbb B\); Lipschitz follows by taking the reciprocal of the bounded-below support of the bounded polar body. We claim \(\mathbb E_Q H_0\ge c d^5\).

Suppose a sequence violated the claim in the limit, and take a radial mismatch of order \(d\) at angle \(\theta_d\). If its angular distance to every reference vertex direction, divided by \(d\), tends to infinity, the active reference facet factor at the radial endpoint of \(Q\) has absolute value at least \(c d\) on an angular interval of length \(c'd\). That facet remains the reference active one on the interval by the distance condition and radial Lipschitz. All other factors are bounded below except possibly the next adjacent edge's factor, which is at least a constant times the angular vertex distance, in particular \(\gg d\), since the endpoint perturbation is \(O(d)\). This gives a surface integral larger than a constant times \(d^5\), contradiction.

Otherwise \(\theta_d\) is within \(O(d)\) of some vertex direction; pass to that fixed vertex \(v\). Use local Cartesian axes centered at \(v\) with vertical axis along \(v/|v|\). Both adjacent lines have finite distinct slopes because their normals dot \(v/|v|\) positively. In a fixed smaller neighborhood the outer boundary of \(P\) is the upper graph \(F_P=\min(L_1,L_2)\) of the two lines through zero, and the competitor is an upper concave graph \(F_Q\). These graphs are uniformly Lipschitz there (use convexity and a fixed larger graph interval) and differ by \(O(d)\) uniformly by Hausdorff closeness and that Lipschitz bound. The radial mismatch selected above yields a vertical mismatch of order \(d\) at tangential coordinate \(O(d)\): the radial direction differs from the vertical by \(O(d)\), so the tangential shift between the two radial endpoints is only \(O(d^2)\).

Blow up the graphs by \(x\mapsto x/d,\ y\mapsto y/d\). Along a subsequence they converge locally uniformly to a continuous graph \(F\) on the full line with \(|F-\min(L_1,L_2)|\) bounded globally, while retaining a nonzero mismatch on some bounded interval. Near this vertex the other factors of \(G\) are uniformly bounded away from zero. The angular measure on the graph and its horizontal measure are uniformly comparable, since the world coordinate is \(v+x e_x+F_Q(x)e_y\) with vertical component bounded away from zero and bounded graph slopes. Thus \(o(d^5)\) surface integral forces \((F-L_1)(F-L_2)=0\) on each bounded interval, by rescaling squared distances to both lines (power \(d^4\)) and horizontal measure (power \(d\)). A continuous graph taking values only on those two distinct intersecting lines can switch between them only at their meeting point. Bounded distance from the reference wedge at both infinities forces the correct branch on each half-line, so it is exactly the reference wedge. Contradiction. This proves the lower fifth-power bound.

Choosing the third summary as \(\mathbb E(H_0+\varepsilon B)\), the local positivity inequality and the noisy centroid recentering therefore give \(O(\delta^{1/5})\). For sharpness, clip all corners at depths proportional to a small \(s\), with first-order removed areas \(s^2\lambda_i\), all \(\lambda_i>0\) chosen so \(\sum_i\lambda_i v_i=0\) (zero is interior). Such cuts are homothetic near each corner, and the resulting centroid shift is \(O(s^3)\). Restore the centroid by that translation. The Hausdorff error is order \(s\). Unclipped facet parts then have \(G^2=O(s^6)\); new cut edges have \(G^2=O(s^4)\) on angular measure \(O(s)\). Thus \(H_0\)-expectation is \(O(s^5)\). The \(B\) change from removed triangles is \(O(s^6)\) (area \(O(s^2)\), integrand \(O(s^4)\)). Its additional translation change is \(O(s^5)\), since \(\mathbb E_P\nabla B=0\) by the boundary vanishing, and the clipped average gradient differs by \(O(s^2)\). Consequently this menu's residual is \(O(s^5)\) and the fifth-root modulus is sharp.

All claims use ordinary polynomial expectations. No assertion of fifth-root optimality over *other* polynomial menus is made; the continuous gauge menu remains cubic root and the capped polynomial menu square root.

Compare the [capped polynomial square-root result](capped-polynomial-inverse.md) and [continuous gauge cube-root result](continuous-gauge-inverse.md). This no-cap score is polynomial and analytically checked, but its fifth-root sharpness is not an optimality claim over all polynomial menus.

Related context is [Kousholt and Schulte, Reconstruction of convex bodies from moments](https://pure.au.dk/ws/files/101273532/math_csgb_2016_07.pdf) (geometric moment determining families and stability). Here the menu is target-calibrated, normalized, and compressed; no priority claim is made.
