# Forced axial square gives actual any-angle raw twelfth and fourteenth repair
Hand proof plus exact BigInt coefficient certificate. This proves uniqueness among all measurable competitors for this fixed target; it does not solve Gardner's universal four-direction problem.

Let
\[
 a=3x+y,\quad b=x-3y,\quad A=21/2,\quad
 Q=(A^2-a^2)(A^2-b^2)-100,\qquad
 K=\{|a|,|b|\le A,\ Q\ge0\}.
\]
The four old normals are \(x,y,2x+y,-x+2y\). For any new linear form \(L=ux+vy\) whose normal is not proportional to any of the old normals, either one of
\[
  \int_K (ux+vy)^{12}\,dx\,dy,qquad
  \int_K (ux+vy)^{14}\,dx\,dy
\]
**on its own**, measured in addition to the four exact old profiles, determines \(K\) up to area-zero symmetric difference among all Lebesgue measurable sets. This includes the entire degree-12 bad angular range for global polynomial exact scores. The repair mechanism is a discontinuous piecewise-polynomial old ridge separator, not a global polynomial exact separator.

## 1. An old axial certificate freezes a square and four outer corner regions
The true target is strictly convex: on the open shape square the sum \(\log(A^2-a^2)+\log(A^2-b^2)\) has strictly negative definite Hessian, and \(K\) is its superlevel set at \(\log 100\). The gradient is nonzero on \(\partial K\). Quarter-turn \((x,y)\mapsto(-y,x)\) preserves \(K\).

Let \(r\) be the unique value in \((5/2,21/8)\) such that
\[
  (A^2-16r^2)(A^2-4r^2)=100.
\]
On this interval the two factors are nonnegative and decreasing, with strict product decrease before the upper endpoint. At \(r=5/2\), the product is \(13981/16>100\); at \(21/8\), it is zero. Each of \((\pm r,\pm r)\) is on the true oval, by quarter-turn from \((r,r)\); hence the whole axis-parallel square \([-r,r]^2\) is in \(K\). At \((r,r)\) write \(U=A^2-16r^2\), \(W=A^2-4r^2\), so \(W>U>0\). Since \(a=4r,b=-2r\) there,
\[
  Q_x=-24rW+4rU<0,\qquad Q_y=-8rW-12rU<0.
\]
Thus the outward supporting normal \(-\nabla Q\) has both components positive: \(K\) misses the outer quadrant \(x>r,y>r\). The analogous exclusion holds at each outer corner by quarter-turn.

Define the old additive step score
\[
 C(x,y)=1_{\{|x|\le r\}}+1_{\{|y|\le r\}}-1.
\]
It is +1 in the central square, -1 in the outer corner regions, and zero on the remaining four arms, up to the boundary lines. Thus \(C(1_K-1_E)\ge0\) for every measurable \(E\). Its integral is zero if the two axial profiles agree, because \(C\) is an axial ridge sum and area also agrees. As a result every old-exact competitor \(E\) agrees with \(K\) a.e. on the central square and the outer corners.

Also both axial profile bounds force any old-exact candidate a.e. into \(D=[-21/5,21/5]^2\): \(K\subset D\) by \(x=(3a+b)/10,y=(a-3b)/10\). On all of \(D\), \(Q\) is positive on the true interior and negative off \(K\); a false branch would require both \(|a|,|b|>A\), yielding either \(|x|>4A/10\) when their signs are the same or \(|y|>4A/10\) when opposite. Hence possible disagreements are confined to the four arms within \(D\). Their two positive-axis representatives lie in the larger rational boxes
\[
 B_x=[5/2,21/5]\times[-21/8,21/8],\qquad
 B_y=[-21/8,21/8]\times[5/2,21/5],
\]
and the other two lie in \(-B_x,-B_y\).

## 2. Polynomial multiplier only needs positivity on those arms
Use the old fibre derivative product
\[
 \mathcal D=-2\partial_x^3\partial_y+3\partial_x^2\partial_y^2+2\partial_x\partial_y^3.
\]
For \(\Pi=uv(2u+v)(-u+2v)\ne0\), one has \(\mathcal D(L^m)=(m)_4\Pi L^{m-4}\), where \((m)_4=m(m-1)(m-2)(m-3)\). The prior multiplier recurrence gives a polynomial \(R\) satisfying
\[
 \mathcal D(QR)=L^{m-4}.
\]
For completeness, in shape coordinates the symbol is \(-21(\partial_a^4+\partial_b^4)-88\partial_a^3\partial_b+426\partial_a^2\partial_b^2+88\partial_a\partial_b^3\). On each homogeneous degree, \(R_j\mapsto\mathcal D(a^2b^2R_j)\) is invertible: in the factorial basis it is the banded matrix with main diagonal 426 and off-diagonal absolute row sum at most 218 times an invertible positive diagonal. Descend from degree \(m-4\) using the homogeneous components of \(Q\). Consequently the homogeneous kernel of \(\mathcal D\) is the span of the powers of the four old forms: below degree four the powers already span by Vandermonde; at every higher degree surjectivity follows by restricting the input to \(a^2b^2R_j\), leaving dimension four and the four independent old powers in the kernel. Thus
\[
 QR=\sum_i p_i(L_i)+\frac{L^m}{(m)_4\Pi}
\]
for old univariate polynomials \(p_i\). All homogeneous parts of \(R\) have even total degree when \(m\) is even.

The companion exact replay `forced-core-twelfth-fourteenth-repair-replay.js` certifies \(R>0\) on \([-1,1]_s\times B_x\) and \([-1,1]_s\times B_y\) for \(L=x+s y\) and \(m=12,14\). This is the complete angle range after a quarter-turn (which preserves the old menu and \(\mathcal D,Q\)) and rescaling; no normal with \(\Pi=0\) is claimed. Even total degree gives the opposite arms. The replay uses the exact homogeneous coefficient recurrence with \(Q_4=9x^4-48x^3y+46x^2y^2+48xy^3+9y^4\), \(Q_2=-(2205/2)(x^2+y^2)\), \(Q_0=192881/16\). It converts the exact rational coefficient array to a tensor Bernstein expansion on each rational box, then bisects cyclically by axis using exact de Casteljau. Every accepted leaf has all coefficients strictly positive.

| m | \(B_x\) nodes/depth | \(B_y\) nodes/depth |
|---|---:|---:|
| 12 | 3/1 | 5/2 |
| 14 | 9/4 | 19/7 |

If \(E\) matches the chosen scalar and the old profiles then \(\int_D QR(1_K-1_E)=0\). Away from the four active arms the integrand vanishes a.e. by the axial step certificate. On the arms \(QR(1_K-1_E)\ge0\), strictly where the indicators differ away from the null boundary, because \(R>0\). Therefore \(|K\triangle E|=0\), as claimed.

Equivalently this constructs a genuine global weak sign score on the old support envelope using nonpolynomial old ridges: \(QR+M C\) where \(M>\sup_D|QR|\). On the frozen square and corners the added step fixes the sign, and on the arms it is zero. This explains explicitly why the previously verified global-polynomial nonexistence at degree 12 posed no contradiction. No claim for actual uniqueness or failure at degrees 16, 18, or 20 is made. The analytic proof and multiplier certificate are not Lean formalized.
