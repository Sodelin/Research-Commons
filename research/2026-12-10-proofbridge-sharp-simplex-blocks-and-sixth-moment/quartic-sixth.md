# Any fifth raw sixth moment also repairs the fixed Gardner four

Let \(K_0\) be the same quartic target and let the four fixed Gardner profiles \(x,y,2x+y,-x+2y\) be exactly measured. Then for **any** fifth normal \(L=ux+vy\) distinct from the old four, the single raw scalar \(\int L^6\,1_{K_0}\) suffices to distinguish \(K_0\) from every measurable competitor. Likewise \(K_0\) is a strict directional extremizer of this sixth moment over the whole old-profile fibre, with the same angular sector signs as the fourth-moment result. Degree four remains the least possible degree, not the only possible degree. The proof constructs a strictly positive quadratic multiplier on the old quartic sign separator.

## Differential construction

Use \(\lambda=A^2\); the homogeneous pieces of the old separator are
\[
 Q_4=9x^4-48x^3y+46x^2y^2+48xy^3+9y^4,\quad
 Q_2=-10\lambda(x^2+y^2),\quad Q_0=\lambda^2-100.
\]
Set \(D=-2\partial_x^3\partial_y+3\partial_x^2\partial_y^2+2\partial_x\partial_y^3\), which is the product of the four constant directional derivatives along the old fibres. In particular it vanishes on arbitrary polynomials of the four old forms, \(DQ_4=1704=24\cdot71\), and
\[
 D(L^6)=360\,\Pi(u,v)L^2,\qquad \Pi(u,v)=uv(2u+v)(-u+2v).
\]

Seek \(r_2=r_{xx}x^2+r_{xy}xy+r_{yy}y^2\) with \(D(Q_4r_2)=L^2\). The map to the three output coefficients has columns
\[
 (10800,1632,-1080),\quad(-2880,14184,2880),\quad(-1080,-1632,10800).
\]
Write \(t=r_{xx}+r_{yy},\,p=r_{xx}-r_{yy},\,q=r_{xy}\). Summing and subtracting the first and last rows gives
\[
 t=(u^2+v^2)/9720,\qquad
 M\begin{pmatrix}p\\q\end{pmatrix}
 =\begin{pmatrix}u^2-v^2\\2uv\end{pmatrix},
 \qquad M=\begin{pmatrix}11880&-5760\\1632&14184\end{pmatrix}.
\]
The matrix \(M^TM-9720^2 I\) is positive definite: its two diagonal entries are \(49\,319\,424,139\,885\,056\), its off-diagonal entry \(-45\,280\,512\), and its determinant \(4\,848\,725\,621\,145\,600\). Hence \(p^2+q^2<t^2\) for a nonzero \(L\), since the output vector has norm \(u^2+v^2\). Thus \(r_2\) is positive definite. Also \(D((x^2+y^2) r_2)=12t\), so set \(r_0=(5\lambda/71)t>0\), giving \(D(Q_2r_2+Q_4r_0)=0\).

## Exact moment transfer

Put \(R=r_2+r_0\). Its strict global positivity preserves the signs of \(Q\) on the old axial support enclosure. The homogeneous degree-six component of \(QR\) satisfies \(D(Q_4 r_2)=L^2\), and therefore
\[
 Q_4 r_2-\frac{1}{360\,\Pi(u,v)}L^6\in\ker D.
\]
On homogeneous degree-six binary forms, \(\ker D\) is exactly the span of the four old sixth powers. To see this, any homogeneous output quadratic is a linear combination of three squared linear forms selected away from the four old normals; their sixth powers map to nonzero multiples of those squares under \(D\). Thus this map has rank three and kernel dimension four, containing the four linearly independent old sixth powers (by Vandermonde). On homogeneous degree four the kernel similarly has dimension four, as \(DQ_4\ne0\), and is exactly the span of the four old quartic powers. Our choice of \(r_0\) puts the degree-four component in that kernel, and every lower component is old-measurable (all binary quadratic polynomials are in the old span). Hence for any \(E\) with the old four exact profiles,
\[
 \int QR(1_{K_0}-1_E)
 =\frac{1}{360\,\Pi(u,v)}\int L^6(1_{K_0}-1_E).
\]
The left side is strictly positive for every distinct \(E\) a.e. (all candidates are in the old axial support enclosure), so the raw sixth moment distinguishes all such competitors and has the indicated signed extremum.

All algebra is finite exact and the additivity-to-sign uniqueness step is the prior classical one. No claim for all higher even moments, arbitrary targets, or universal Gardner 2.8 is made.

The quartic target, its axial enclosure, and the original degree-four construction are defined in the [preceding packet](https://github.com/Sodelin/Research-Commons/tree/79ff82e68d79998ae44b02fe95c1ffd56a2cd4ae/research/2026-12-10-proofbridge-cap-free-simplex-quartic-and-winding-six). The [Node replay](check-sixth.js) and [Lean arithmetic](GardnerSixthArithmetic.lean) check finite algebra only, not the analytic moment-to-sign implication.
