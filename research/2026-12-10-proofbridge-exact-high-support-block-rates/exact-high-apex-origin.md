# Exact high supports improve recovery of the reference vertices

In the calibrated simplex degree-three problem, fix a block branch with \(m\) representative coordinates. Suppose each representative high support is known exactly: \(\max_Q x_i=1\). Then every high reference block vertex is attained within \(O(\sqrt\delta)\), and the all-low reference vertex is attained within
\[
O(\delta^{1/(m+1)}).
\]
Both statements are cap-free and do not require a volume floor. For \(m\ge2\) the low-vertex exponent is sharp, as stated at the end. This note concerns the distances of reference vertices **to** \(Q\), not the reverse outer inclusion on smaller intermediate branches.

The proof below replaces the Diskant-based low erosion by a simpler exact cone construction using the known actual apex. It removes the \(\delta^{1/(d-1)}\) loss from the recovered low vertex.

## 1. Exact containing low section from an actual apex

As before whiten the competitor and keep \(x_i\) as the calibrated affine heights; their gradient lengths are bounded above and away from zero. The whitened bodies are bounded and all subsequential limits are full-dimensional. Fixed interior sections consequently contain uniform transverse inballs. The physical representative projection tends to the standard \(m\)-simplex by cap-free localization.

Fix \(b=2/3\), let \(p_i\in Q\) be any actual high point \(x_i(p_i)=1\), and write \(K_{i,u}=Q\cap\{x_i=u\}\). For every \(r<b\) in the support define
\[
V_{i,r}=p_i+\frac{1-r}{1-b}(K_{i,b}-p_i).
\]
Any point of \(Q\) at height \(u\le b\) moves toward the actual \(p_i\) into \(K_{i,b}\), by convexity. Thus it projects from \(p_i\) to a point of \(V_{i,r}\) at height \(r\); in particular \(K_{i,r}\subseteq V_{i,r}\). The latter is exact, with no geometric displacement.

The sectional volume of \(V_{i,r}\) is \(((1-r)/(1-b))^{d-1}|K_{i,b}|\). By the tangent fit, the normalized density has relative error \(O(\delta)\) from the fitted cone at \(b\), and relative error \(O(\delta/r^2)\) at small positive \(r\gg\delta\). The fitted apex \(B_i=1+O(\delta)\) is \(O(\delta)\) from the actual apex height one; hence the formula for \(|V_{i,r}|\) differs from the fitted cone's section volume by \(O(\delta)\). Coarea's proportionality constants in whitened coordinates stay bounded. Therefore
\[
|V_{i,r}\setminus K_{i,r}|\le C\delta/r^2. \tag{1}
\]
The estimate is uniform over \(r\) in any interval of fixed positive multiples of a common scale \(h\to0\) with \(h\gg\sqrt\delta\).

## 2. Off-block coordinates of actual high points have error \(O(\sqrt\delta)\)

A repeated coordinate differs from the representative by \(O(\sqrt\delta)\) throughout \(Q\), and every coordinate is at least \(-O(\sqrt\delta)\). See the preceding [within-block estimate](https://github.com/Sodelin/Research-Commons/tree/7146d93a078de4addfde4e4ebee96665addc0db9/research/2026-12-10-proofbridge-sharp-simplex-blocks-and-sixth-moment/simplex-transverse.md) and [low endpoint estimate](https://github.com/Sodelin/Research-Commons/tree/7146d93a078de4addfde4e4ebee96665addc0db9/research/2026-12-10-proofbridge-sharp-simplex-blocks-and-sixth-moment/simplex-low-end.md). For different representatives \(i,j\), suppose \(h=x_j(p_i)>0\) and \(h/\sqrt\delta\to\infty\); by block localization \(h\to0\). Take the fixed interior level \(a=1/(16d)\) and mix \(K_{i,a}\) with \(p_i\). For \(u\in[1/3,1/2]\), its homothetic section is an inner subset of \(K_{i,u}\), and all its j-coordinates are at least \(c h\), since the base coordinates are at least \(-O(\sqrt\delta)\). Its volume is \(((1-u)/(1-a))^{d-1}|K_{i,a}|\), which differs from \(|K_{i,u}|\) by only \(O(\delta)\) uniformly on the band. Indeed both compare to the same fitted cone volume there, and its fitted high level differs from one by \(O(\delta)\). Integrating in \(u\) by coarea gives
\[
|Q\cap\{1/3\le x_i\le1/2,\ x_j\le c h/2\}|\le C\delta. \tag{2}
\]

On the other hand consider \(r=x_j\in[c h/4,c h/2]\). The true container \(V_{j,r}\) of §1 has a point whose i-coordinate tends to \(5/12\): at level \(b\) choose a point of \(Q\) with \(x_i=(1-b)5/12\), possible since these coordinates extend to a fixed point in the interior of the limiting representative projection; transfer it from \(p_j\) to level \(r\), using \(x_i(p_j)\to0\). The container has bounded diameter and a uniform transverse inball. A fixed small-ratio copy of the inball mixed with that point gives uniformly positive sectional volume with \(x_i\in[1/3,1/2]\). By (1) the true section loses only \(O(\delta/h^2)=o(1)\) of it, uniformly in \(r\). Coarea then gives a lower bound \(c' h\) on the volume in (2), a contradiction. Thus the positive leak is \(O(\sqrt\delta)\) as well. This proves that actual representative high points approximate all high block vertices to this order.

## 3. Low-corner induction without a fixed-section Hausdorff error

Suppose the origin were missed by much more than \(\delta^{1/(m+1)}\). Since all coordinate lower bounds and within-block coordinate differences are \(O(\sqrt\delta)\), this entails a subsequence with \(h=\min_Q\sum_{\rm rep}x_i>0\), \(h\to0\), and \(\delta=o(h^{m+1})\). In particular \(h\gg\sqrt\delta\).

Repeat the positive-volume induction from the all-block note. Explicitly, for a distinguished representative \(i\), positive fixed \(\theta,\rho\), \(k\) other chosen low representatives, and fixed open windows about prescribed strictly positive values \(w_\ell\) for the remaining representatives with sum \(<1\), we produce volume at least \(c h^k\) at height \(x_i=\theta h\), with the \(k\) low coordinates bounded in absolute value by \(\rho h\). For \(k=0\), choose in \(K_{i,b}\) a point with other coordinates \((1-b)w_\ell\) using the fixed interior of the limiting projection. Its image in \(V_{i,\theta h}\) approaches those windows since all off-block apex coordinates tend to zero. The uniform inball then supplies fixed positive volume there, which survives (1).

For \(k\ge1\) choose a new low representative \(j\) distinct from \(i\). By the induction hypothesis obtain volume \(\gtrsim h^{k-1}\) at \(x_j=\theta' h\), with the other \(k-1\) low coordinates at tolerance \(\rho' h\), and the nonlow source coordinates in small fixed windows about \(x_i=a\) and \(x_\ell=(1-a)w_\ell\), where \(0<a<b\) is fixed. Their prescribed positive values sum to less than one. Transfer this volume centrally from \(p_i\) to \(x_i=\theta h\). Every source point maps **directly** into \(V_{i,\theta h}\), since its i-height is below \(b\), as proved in §1. The perspective factor is bounded and close to \(1/(1-a)\) on the source windows. The nonlow coordinates land in their target windows. By §2 the off-block apex coordinates are \(O(\sqrt\delta)=o(h)\); thus sufficiently small \(\theta',\rho'>0\) ensure all the new low coordinates lie in \([-\rho h,\rho h]\). The perspective has sectional Jacobian \(\asymp h\), because its source hyperplane is at distance \(\asymp h\) from the apex and the target hyperplane is at distance \(\asymp1\); the exact determinant formula is in the all-block note. It produces volume \(\gtrsim h^k\) in the actual containing section. By (1) only \(O(\delta/h^2)=o(h^k)\) is missing from the true section, since \(k+2\le m+1\). This proves the induction.

For \(k=m-1\) take \(\theta=\rho=1/(4m)\), giving a point with representative sum at most \(h/4\), contradiction. The all-low vertex bound follows. In particular the full directed distance from the block simplex **to** \(Q\) is \(O(\delta^{1/(m+1)})\) by convexity.

