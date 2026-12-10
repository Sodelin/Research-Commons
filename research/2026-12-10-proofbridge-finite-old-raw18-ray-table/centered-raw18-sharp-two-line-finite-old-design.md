# Sharp two new centered raw18 sensing lines when old data are finitely compressed

Fixed target \(K\), old normals \(x,y,2x+y,-x+2y\). A finite old test is the integral of a finite piecewise-polynomial function of one old level against the set indicator; real break levels and jumps are allowed. Among all designs using finitely many such old tests plus ordinary centered raw eighteenth moments at new normals, the **minimum number of new directional sensing lines is two** to determine \(K\) among measurable sets. Moreover the successful pair can include any prescribed new normal. The upper uses at most four old test scalars, one in each old direction. It may use one new aggregate scalar rather than reporting two values, but it must access the two new directions. No claim is made about minimum old test count.

**Lower.** For every finite old spline bank and every single new raw18 line, the actual measurable impostor theorem in centered-raw18-no-finite-old-spline-compression.md applies. It allows the entire bank to be designed with knowledge of the line, so it is a design lower bound. Zero new lines cannot help either. This does not refute determination by the *full* old profiles plus one centered raw18 line.

**Upper.** Choose the other new normal via every-angle-two-fixed-companion-raw-eighteenth.md and its exact replay. In its normalized coordinate chart choose \(u=(1,s)/\sqrt{1+s^2}\) and \(v=(-3,4)/5\) for \(s>0\), \(v=(4,3)/5\) for \(s<0\); undo the chart rotation. Let the centered two-ray pointwise aggregate be \(A(z)=L_u(z)^{18}/\Pi(u)+(625/44)L_v(z)^{18}\), and choose the polynomial \(R\) normalized by
\[
 D(QR)=DA/(18)_4,\qquad QR-A/(18)_4=\sum_{\ell\ {\rm old}}P_\ell(\ell).
\]
The exact companion theorem's Bernstein calculation gives \(R>0\) on every axial arm in the box \(D_0=[-21/5,21/5]^2\), after applying the harmless positive normalization. Here \(D\) is the constant-coefficient operator, and \(D_0\) is the spatial box. Every \(P_\ell\) is a univariate polynomial of degree at most 18, by the homogeneous kernel description.

Let \(r_0\) be the diagonal axial square radius of \(K\). The old step
\[
 S(z)=\mathbf 1_{|x|\le r_0}+\mathbf 1_{|y|\le r_0}-1
\]
is +1 on the square inside \(K\) and −1 at the diagonal outer corners, which lie outside \(K\); these are the same exact geometric square guards as in the companion theorem. On the remaining axial arms \(S=0\), and \(QR\) already has strict correct sign by the multiplier certificate. Pick \(M>\sup_{D_0}|QR|\), obtaining the strict K-sign score \(QR+MS\) a.e. in \(D_0\).

To realize this score using only one old scalar per direction, without assuming the candidate is bounded, on \(|t|\le21/5\) use axial test functions
\[
 f_x(t)=P_x(t)+M(\mathbf1_{|t|\le r_0}-1/2),\qquad
 f_y(t)=P_y(t)+M(\mathbf1_{|t|\le r_0}-1/2).
\]
Extend both axial functions outside this interval by \(-C(1+t^{18})\), with \(C\) chosen below. Keep the two oblique test functions \(P_{2x+y}\) and \(P_{-x+2y}\) unchanged. All four are allowable finite piecewise polynomials. Define the full planar score \(F(z)=A(z)/(18)_4+\sum_{\ell\ {\rm old}} f_\ell(\ell(z))\). On \(D_0\) it is exactly \(QR+MS\). Outside \(D_0\), put \(m=\max(|x|,|y|)>21/5\). The sum of the raw aggregate, two oblique polynomials and bounded inside-interval axial contributions is at most \(C_0(1+m^{18})\) for some finite \(C_0\), because the polynomials there have degree at most 18. This design therefore uses old pieces of degree at most 18. At least one outside axial penalty is \(-C(1+m^{18})\), and any other outside axial penalty is nonpositive. Choose \(C>C_0\), yielding strict negativity outside. This does not require separate exterior strip measurements.

For a measurable candidate with the same four finite old test values and same two centered raw18 values (Lebesgue integrals with the finite values for \(K\)), the score pairing with \(1_K-1_E\) is zero by equality. All terms are integrable by the finite measurement requirements; in particular the negative axial penalties have bounded positive parts and enforce integrable tails. But that pairing is strictly positive for any nonzero K-sign disagreement, since the score has the correct strict sign a.e. This gives exact recovery. Hand algebra plus the already audited exact two-companion sign theorem; not Lean-compiled.
