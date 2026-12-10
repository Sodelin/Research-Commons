# Exact high supports: sharp Hausdorff exponent on every proper block

Fix a proper \(m\)-block branch (\(2\le m<d\)) of the calibrated simplex problem, with normalized directional moments \(1,2,3\) and residual \(\delta\). Suppose that the \(m\) representative high supports are all exactly one. Then for arbitrary convex competitors,
\[
\sup_{q\in Q}\operatorname{dist}(q,S_\pi)=O(\sqrt\delta),
\qquad
d_H(Q,S_\pi)=O(\delta^{1/(m+1)}).
\]
The Hausdorff exponent is sharp: the [low-face truncations](matching-lower.md) attain it while having **every one of the \(d\)** high supports exact. No vertex cap or volume floor. This supersedes the weaker fixed-high outer exponent \(1/(d-m+1)\) for proper branches.

The new step is a projective fiber chart in which actual high points generate coordinate translations. Near equality of fixed measured slices bounds the increase of nested fibers by \(O(\delta)\). An outward point would uniformly dilate a positive-dimensional fiber, violating that budget.

## 1. Uniform actual-apex sectional budget

Work after whitening each competitor. The bodies have uniformly bounded diameter and a uniform positive Euclidean inradius: subsequential compactness and identity covariance preclude degenerate limits. The original calibrated \(x_i\) are retained as affine functions with bounded, nonvanishing gradient norms. Let \(x=(x_1,\ldots,x_m)\) consist of one representative per block. Their joint projection \(x(Q)\) converges to the standard \(m\)-simplex. Actual high points \(p_i\) with \(x_i(p_i)=1\) have \(x(p_i)=e_i+O(\sqrt\delta)\) by the previous exact-high vertex result.

Let \(K_{i,t}=Q\cap\{x_i=t\}\). In any fixed interior band \(0<t<b<1\), with \(b\) fixed above the entire band, define
\[
V_{i,t}=p_i+\frac{1-t}{1-b}(K_{i,b}-p_i).
\]
It contains \(K_{i,t}\) exactly. More generally, if a point lies on a ray from \(p_i\) through any \(Q\)-point of calibrated height below \(b\), then its intersection with the \(t\)-plane belongs to \(V_{i,t}\): march the \(Q\)-point toward \(p_i\) to the actual section at \(b\). The fixed-slice cone-density estimates give, uniformly in the band,
\[
|V_{i,t}\setminus K_{i,t}|\le C\delta. \tag{1}
\]
Indeed the actual-apex volume ratio is \(((1-t)/(1-b))^{d-1}\), while fitted density ratios give the same value up to \(O(\delta)\) because the fitted apex is \(1+O(\delta)\). Coarea changes volumes by a bounded factor. In particular the full-dimensional volume of the union of these sectional defects over any fixed band is \(O(\delta)\).

## 2. A projective chart with nested fibers

The linear part \(R\) of \(x\) has a uniform lower bound on its least positive singular value and full rank \(m\): a unit direction of small projected gradient would give small width in \(x(Q)\), contrary to convergence to the standard \(m\)-simplex while the whitened diameters are bounded. Choose a bounded whitened point \(o\) with \(x(o)=0\) by the bounded right inverse. Put \(A=[x(p_1)\ \cdots\ x(p_m)]\), so \(A=I+O(\sqrt\delta)\), and let \(B\) have columns \(p_i-o\). Every point has the affine representation
\[
q=o+z+B w,\qquad w=A^{-1}x(q),\quad z\in E:=\ker R.
\]
Both the chart and its inverse have uniformly bounded linear parts (use an orthonormal basis of \(E\)); all calibrated high points are exactly \((w,z)=(e_i,0)\). Write \(H'=\sum_i w_i\).

In the projective region \(H'<1\), use \(u=w/(1-H')\), \(y=z/(1-H')\). The inverse on positive \(u\) is
\[
\Phi(u,y)=o+\frac{y+B u}{1+\sum_i u_i}.
\]
Write \(Y(u)=\{y\in E:\Phi(u,y)\in Q\}\). For every \(L\ge0\) and representative \(i\),
\[
\Phi(u+Le_i,y)
=\frac{1+\sum u_i}{1+\sum u_i+L}\,\Phi(u,y)
 +\frac{L}{1+\sum u_i+L}\,p_i .
\]
Thus \(Y(u)\subseteq Y(u+Le_i)\) by convexity. Also, on any fixed bounded box of strictly positive \(u\), all measured \(x_i(\Phi(u,y))\) lie in compact interior subintervals of \((0,1)\), independent of \(y\), because
\[
x(\Phi(u,y))=A u/(1+\sum u_i)
\]
and \(A\to I\). The Jacobian of \(\Phi\) is uniformly bounded above and below there: in the linear chart it is \((1+\sum u_i)^{-(d+1)}\). The bounded affine changes preserve these bounds.

## 3. The fiber-volume growth budget is \(O(\delta)\)

Fix a compact box \(U\) of strictly positive \(u\), a constant \(L>0\), and a representative \(i\). Choose \(b<1\) above the measured i-heights of both \(U\) and \(U+Le_i\), possible by the preceding interior bounds. If \(u\in U\) and \(y\in Y(u+Le_i)\setminus Y(u)\), then \(q'=\Phi(u+Le_i,y)\) belongs to \(Q\) and \(q=\Phi(u,y)\) does not. They are on the same ray from the actual \(p_i\), and \(q'\) has i-height below \(b\). Thus \(q\) is in the exact sectional container \(V_{i,x_i(q)}\), not in \(K_{i,x_i(q)}\). By (1) and the uniformly nonzero chart Jacobian,
\[
\int_U |Y(u+Le_i)\setminus Y(u)|_E\,du\le C\delta. \tag{2}
\]
All fibers are convex compact sets; the integrand is measurable by the jointly continuous chart and closedness of \(Q\).

Fix \(u^-=(1,\ldots,1)\) and some fixed \(u^+=(M,\ldots,M)\) with \(M>1\). Let \(U=[1/2,3/4]^m\) and \(L>M\). For each \(u\in U\), monotonicity gives
\[
Y(u^+)\setminus Y(u^-)\ \subseteq\ Y(u+L\mathbf1)\setminus Y(u).
\]
Telescope the nested difference on the right by its \(m\) single-coordinate additions. Apply (2) on the \(m\) fixed translates of \(U\) and divide by \(|U|\). The result is
\[
|Y(u^+)\setminus Y(u^-)|_E\le C_M\delta. \tag{3}
\]

Moreover \(|Y(u^-)|_E\) is bounded uniformly below. In fact its fixed projected point \(A u^-/(1+m)\) stays a fixed distance inside the standard representative simplex for small residual. A compact neighborhood of it is contained in \(x(Q)\), by convex Hausdorff convergence. To see a full transverse inball directly, take a uniform full inball of the whitened \(Q\), centered at \(c\). A sufficiently small fixed weight on this inball can be paired with a point of \(Q\) whose projection is adjusted so the resulting ball's center projects exactly to \(A u^-/(1+m)\); the adjusted projection is still in the prescribed compact neighborhood. The resulting ball gives a uniform transverse \((d-m)\)-ball at this fiber. Passing into \(y\)-coordinates scales it by a fixed factor.

## 4. An outward point would expand a fiber

If some \(q_0\in Q\) has \(H'(q_0)>1\), mix it with the mean of the \(m\) actual high points at fixed weight \(1/2\) to obtain \(p\in Q\) with \(H'(p)=1+h\), where \(h=(H'(q_0)-1)/2\). Its \(w\)-coordinates \(w_p\) are positive and bounded for small residual because \(w(q_0)\) lies \(o(1)\) from the standard simplex. Also \(h=o(1)\) by localization.

For every \(y\in Y(u^-)\) mix \(q=\Phi(u^-,y)\) with this same \(p\) at a fixed weight \(\lambda\in(0,1)\), say \(1/4\) on \(p\). Write \(r_0=1/(1+m)\). The mixture has
\[
r=1-H'((1-\lambda)q+\lambda p)=(1-\lambda)r_0-\lambda h>0.
\]
Its projective \(u\) is
\[
u'=\frac{(1-\lambda)r_0u^-+\lambda w_p}{r}
\]
independent of \(y\); it satisfies \(u'\ge u^-\) and is uniformly bounded. Choose the earlier \(M\) large enough to have \(u'\le u^+\) for all small residuals. Its projective fiber coordinate is
\[
y'=\frac{(1-\lambda)r_0}{r}\,y+\frac{\lambda}{r}z_p .
\]
Thus \(Y(u^+)\) contains an affine dilation of \(Y(u^-)\) by factor \(1+c h+O(h^2)>1\). Because the fiber dimension \(d-m\) is positive, and \(Y(u^-)\subseteq Y(u^+)\) independently by monotonicity, its volume increase is at least \(c' h\). By (3), \(h=O(\delta)\).

Consequently every point has \(H'\le1+O(\delta)\). Since \(A=I+O(\sqrt\delta)\) and the representative coordinates stay bounded, the original representative sum is at most \(1+O(\sqrt\delta)\). The original lower support bounds and within-block copy estimates are also \(O(\sqrt\delta)\), proving the outer directed claim. The accompanying [sharp exact-high vertex recovery](exact-high-apex-origin.md) supplies the reverse directed bound \(O(\delta^{1/(m+1)})\). The [fixed-high low-face clipping examples](matching-lower.md) prove sharpness of the resulting full rate.
