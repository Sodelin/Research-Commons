# Sharp angle dependence under arbitrary multicluster coalescence

Fix \(N\ge4\), a moment degree \(d\), and \(m\ge2\) actual measurement normals \(x+t_i(\varepsilon)y\), all slopes distinct for each nonzero \(\varepsilon\). Assume the slopes have finite limits as \(\varepsilon\to0\) (a fixed projective coordinate can always avoid vertical limiting normals). Group them by their equal limit into clusters \(g\) with sizes \(m_g\) and distinct limiting centers \(c_g\). No restriction is imposed on relative rates of coalescence within or between clusters. Let \(b\) be the minimum count \(2\le b\le m\) for which \(R_b(d)=\sum_{k\le d}\min(k+1,b)\) is at least \(2N\) for raw moments, or \(R_b(d)-1\ge2N\) for probability-normalized moments. Assume such \(b\) exists.

For the finite set \(S_g(\varepsilon)\) of slopes in cluster \(g\), define
\[
\gamma_{g,j}=\inf_{p\ \mathrm{monic},\ \deg p=j}\ \max_{t\in S_g}|p(t)|,
\qquad j=0,\ldots,m_g-1.
\]
In particular \(\gamma_{g,0}=1\). Form the multiset of all \(m\) cluster weights \(\{\gamma_{g,j}\}\), and let \(\theta_b\) be its \(b\)-th largest value. **The exact generic inverse Lipschitz order is \(\theta_b^{-1}\)** for the indicated finite moment menu; the upper estimate works on one fixed small vertex neighborhood for all sufficiently small \(\varepsilon\), and the lower order holds at every strict reference on any inverse neighborhood. The generic set may depend on the limiting cluster centers, degree and vertex count, not on the collapse rates. This is solely finite-moment local stability.

For a single cluster put \(\Delta_j=\max_{|T|=j}\prod_{u<v\in T}|u-v|\), with \(\Delta_0=\Delta_1=1\). The order is equivalently \(\Delta_{b-1}/\Delta_b\). For slopes \(t_i=\varepsilon a_i\) with fixed distinct \(a_i\), it reduces to the earlier order \(|\varepsilon|^{-(b-1)}\). If all within-cluster pair distances have comparable power laws, the corresponding exponent of \(\Delta_j\) is the minimum total pair exponent over \(j\)-element subsets. These orders are unchanged by bounded unit-normal row calibration.

## 1. Vandermonde and discrete minimax identities

For any finite distinct slope set \(S\), let \(\Delta_j(S)\) be the largest \(j\)-point Vandermonde absolute value. For \(j<|S|\),
\[
\gamma_j(S)\ \le\ \frac{\Delta_{j+1}(S)}{\Delta_j(S)}
\ \le\ (j+1)\gamma_j(S).
\]
For the first inequality use the monic polynomial whose roots are a maximizing \(j\)-point subset: its value at any extra point, multiplied by \(\Delta_j\), is the Vandermonde of the enlarged set and at most \(\Delta_{j+1}\). For the second, evaluate a monic degree-\(j\) polynomial on a maximizing \((j+1)\)-point subset, replacing the last Vandermonde column by those values. The determinant is unchanged by the lower-degree column combinations, and expansion along the new column bounds it by \((j+1)\max_{S}|p|\,\Delta_j\). The result also holds at \(j=0\) with the constant monic polynomial 1.

The sequence \(\gamma_{g,j}\) decreases once the diameter of the slope cluster is less than 1, since multiplying a monic degree-\(j\) polynomial by \(t-s\) for any \(s\in S_g\) gives \(\gamma_{g,j+1}\le\operatorname{diam}(S_g)\gamma_{g,j}\). Thus taking the top \(b\) or \(b-1\) weights, with ties broken by prefixes, allocates a prefix of slots in each cluster. A prefix of length \(u\) means orders \(0,\ldots,u-1\).

## 2. Every limiting Hermite-jet allocation has generic full rank

Fix any allocation of nonnegative integers \(b_g\le m_g\) with total \(b\). Its jet map consists, for each \(k\le d\), of derivatives of \(t\mapsto M_{k,x+t y}\) at \(c_g\) of orders \(0\le j<b_g\), omitting the automatic zero rows when \(j>k\). The same definition works for normalized moments. Its generic derivative rank is \(2N\).

To prove this, apply an invertible common affine squeeze of the plane to replace every \(c_g\) by \(\eta c_g\), \(\eta\ne0\). Jet rows transform by nonzero factors (a factor \(\eta^j\) for order \(j\), and the common area determinant for the raw data); thus the rank existence statement is unchanged for every \(\eta\ne0\). From the resulting jets at \(\eta c_g\), form Newton-Hermite divided differences on the multiset with each repeated node of multiplicity \(b_g\). Repeated nodes denote the usual divided difference extension by derivatives (order \(j\) at one node is the derivative divided by \(j!\)). At each degree \(k\), use initial segments through order \(\min(k,b-1)\). These transformed rows converge as \(\eta\to0\) to the \(b\)-layer mixed tests \(\binom{k}{j}\int_P x^{k-j}y^j\), with the same normalization if present. Indeed the order-\(j\) divided difference of \(t^\ell\) is zero for \(\ell<j\), one for \(\ell=j\), and the complete homogeneous polynomial of degree \(\ell-j\) in the \(j+1\) interpolation nodes otherwise; the identity extends from distinct to repeated nodes. All limiting derivatives and values follow by the binomial expansion.

The mixed \(b\)-layer Jacobian has a full rank witness by the [previous raw and normalized polygon proofs](https://github.com/Sodelin/Research-Commons/blob/8c738785005c5aea8feffe664b3a0a0b9c60473a/research/2026-12-10-proofbridge-arbitrary-view-rank-and-winding-minima/README.md) (including the asymmetrically perturbed [normalized two-layer witness](angular-mixed-two.md)). Therefore the fixed-center jet allocation also has a full rank witness. Its polynomial or positive-area rational dependence gives a generic full rank set. There are only finitely many allocations \((b_g)\), so their common good set is still generic. This argument does not require moving the actual limiting centers in the experiment: the squeeze only constructs a separate witness polygon for rank at each fixed jet menu.

## 3. Upper conditioning estimate

For each \(\varepsilon\) choose a top-\(b\) prefix allocation. For a slot \(j\) used at cluster \(g\), use its own maximizing \((j+1)\)-point subset, and form the order-\(j\) divided difference of the actual moment rows in that subset. Every denominator in the Lagrange formula for this difference has absolute value at least \(\Delta_{j+1}(S_g)/\Delta_j(S_g)\): deleting its chosen point from the maximizing tuple leaves a Vandermonde at most \(\Delta_j\). Thus the row operation norm is at most \((j+1)/\gamma_{g,j}\le b/\theta_b\). There is no need to use nested subsets for distinct orders; all are drawn from the available menu. These rows converge in value and vertex derivative, uniformly near a fixed reference, to the jet rows at \(c_g\), divided by \(j!\), using the same polynomial divided-difference identity. Convergence holds independently of how fast the nodes approach one another.

At a reference in the common generic set, for each of the finitely many allocations choose an invertible square subset of the limiting jet Jacobian. On a fixed sufficiently small convex vertex neighborhood, the transformed square Jacobian for every possible active allocation is within half its limiting least singular value of the corresponding reference matrix when \(\varepsilon\) is small. Integrating along vertex segments gives a uniform lower Lipschitz bound for transformed data. Applying the row operation bounds gives
\[
d_H(P,Q)\ \le\ C\,\theta_b^{-1}\max_{i,k}|M_{k,t_i}(P)-M_{k,t_i}(Q)|
\]
for competitors on this neighborhood (replace by normalized moments as appropriate). Strictness and the individual support gaps allow the local Hausdorff-to-cyclic matching. Constants may depend on the reference, degree, count and limiting centers, but not on the internal collapse rates.

## 4. Lower conditioning estimate

Choose top \(b-1\) slots, with prefix counts \(r_g\). In each cluster with \(r_g>0\), choose a maximizing \(r_g\)-point Vandermonde subset (and no directions if \(r_g=0\)). At the given strict polygon choose a unit vertex velocity \(h_\varepsilon\) annihilating the measured derivative rows in just these \(b-1\) actual directions. If \(b>2\), this exists by the raw or normalized row count. If \(b=2\), translate parallel to the single chosen ray's lines; it preserves its full profile.

For each degree \(k\), the derivative at the moving slope variable \(t\) is a polynomial \(q_{k,\varepsilon}(t)\), with uniformly bounded coefficients because the velocity is unit and the reference is fixed. It vanishes at selected slopes. At a candidate slope in cluster \(g\), divide by the monic factor whose roots are its \(r_g\) selected nodes. If the degree is smaller this polynomial is identically zero; otherwise the quotient coefficients remain bounded by ordinary monic polynomial division, independently of slope separation (the roots are bounded). The product's maximum within this cluster is at most \(\Delta_{r_g+1}/\Delta_{r_g}\le(r_g+1)\gamma_{g,r_g}\) when there are unused nodes. The next unselected slot satisfies \(\gamma_{g,r_g}\le\theta_b\). If every node was selected the derivative is zero on that cluster. Unselected clusters use the empty product 1 and the same inequality with \(\gamma_{g,0}=1\). Thus all actual moment derivatives along \(h_\varepsilon\) are \(O(\theta_b)\), uniformly.

At fixed strict \(P\), for each vertex choose two independent unit normals from its open exposing cone. The maximum of the absolute values of their dot products with the corresponding vertex velocities bounds the unit velocity norm below by a positive fixed constant. For small vertex perturbations all these exposing choices remain valid. Hence the Hausdorff displacement along \(P+\tau h_\varepsilon\) is at least \(c|\tau|\) for small \(\tau\), uniformly over the unit velocities. Divide any local inverse estimate by \(|\tau|\) and let \(\tau\to0\) to obtain the lower bound \(c'\theta_b^{-1}\).

This theorem concerns actual angular slope sets, and not deliberately chosen auxiliary affine coalescence. The affine transformations in section 2 merely give full-rank existence for every fixed limiting jet menu. No global inversion or Lean formalization is asserted.
