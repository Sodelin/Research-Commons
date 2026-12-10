# Raw18 repair at every new normal with one of two fixed companion normals

For the fixed quartic
\[
 a=3x+y,\quad b=x-3y,\quad A=21/2,\quad Q=(A^2-a^2)(A^2-b^2)-100,\qquad
 K=\{|a|,|b|<A,\ Q\ge0\},
\]
the old full profiles have level normals \(x,y,2x+y,-x+2y\). Write \(M_E(u)=\int (u_1x+u_2y)^{18}1_E\,dx\,dy\) for a unit normal \(u\), and \(\Pi(u)=u_1u_2(2u_1+u_2)(-u_1+2u_2)\).

**Theorem.** Take any prescribed new normal. Apply a quarter turn, and negate the normal if desired, to represent it by \(u=(1,s)/\sqrt{1+s^2}\), \(-1\le s\le1\), excluding old values \(0,1/2\). Pick
\[
 v=\begin{cases}(-3,4)/5,&s>0,\\(4,3)/5,&s<0.\end{cases}
\]
Undo the coordinate quarter turn on the two directions. Then the single linear aggregate
\[
 A_E=\frac{M_E(u)}{\Pi(u)}+\frac{625}{44}M_E(v)
\]
strictly decreases from \(K\) to every different measurable competitor \(E\) with the four old profiles, all statements up to null sets. Thus each prescribed fifth normal can be used with just one other, chosen from two fixed orthogonal lines. These two lines are mapped to each other by a quarter turn. In the sector \(\Pi(u)<0\) the two raw moments have opposite signs in the aggregate; outside it both have positive coefficients. The claim is neither a single-ray result nor a result for arbitrary prescribed pairs. In particular, if an old-exact \(E\) matches the prescribed raw18 alone, it is either \(K\) or its prescribed companion raw18 must be strictly lower than \(K\)'s.

## Square reduction

The old axial supports force \(E\) into \(D_0=[-21/5,21/5]^2\) a.e. On this box \(Q\) has the right sign: if \(|a|,|b|>A\) simultaneously, then either \(|3a+b|>4A\) or \(|a-3b|>4A\), contradicting the axial box. If only one strip fails, \(Q<0\). The quartic is a convex body in its two shape strips, since there it is a superlevel set of the strictly concave function \(\log(A^2-a^2)+\log(A^2-b^2)\).

Let \(l=13053/5000\), \(r_+=26107/10000\). The replay directly checks \(Q(l,l)>0>Q(r_+,r_+)\), that both diagonal points are within the shape strips, and the outward gradient sign along this bracket. Let \(r\) be the diagonal boundary root in that bracket. Quarter turns give all four square corners on \(K\), hence the square is contained in \(K\). At \((r,r)\) the components of \(\nabla Q\) are \(r(-20A^2+32r^2)\) and \(r(-20A^2+224r^2)\), both negative. Its supporting line rules out \(K\) in the strict outward diagonal quadrant; quarter turns give the other three. For \(h=1_K-1_E\), the old-ridge step \(\mathbf1_{|x|\le r}+\mathbf1_{|y|\le r}-1\) has weak sign of \(h\), and its pairing with \(h\) is zero by old equality. It freezes the square interior and all four diagonal corners of the box. The remaining support is contained in the two arm boxes
\[
 [l,21/5]\times[-r_+,r_+],\qquad
 [-r_+,r_+]\times[l,21/5]
\]
and their negatives, up to null edges. No other polygon masks or strip tests are used.

## Polynomial and exact check

Use the constant-coefficient operator
\[
 D=-2\partial_x^3\partial_y+3\partial_x^2\partial_y^2+2\partial_x\partial_y^3.
\]
For a linear form \(J=(u_1,u_2)\cdot(x,y)\) write \(R_J\) for the even spatial polynomial of degree at most 14 solving \(D(QR_J)=J^{14}\). The replay solves the exact square homogeneous systems, consulting no numeric solver. Both \(R_J\) and \(Q\) are centrally even in \((x,y)\). We have \(D J^{18}=(18)_4\Pi(J)J^{14}\). Thus \(QR_J-J^{18}/[(18)_4\Pi(J)]\) belongs to the old ridge kernel when \(\Pi(J)\ne0\). To see the kernel assertion, for homogeneous degree \(j\ge4\), \(D\) is surjective onto degree \(j-4\) by duality with multiplication by its nonzero symbol, so kernel dimension is four; the four distinct old powers are linearly independent by a Vandermonde change of chart. Lower degrees are all spanned by at most four such powers. In particular the kernel terms pair to zero with \(h\).

In the \(s\) chart use \(J=x+s y\), \(B=5v\cdot(x,y)\), and
\[
 W_s=R_J+\frac{6(1+s^2)^7}{25^7} R_B .
\]
The exact rational tensor Bernstein replay proves \(W_s>1\) on both entire arm boxes: for \([0,1]\), both receipts are five nodes/depth two; for \([-1,0]\), horizontal is five/two and vertical is seven/three. Checks at \(s=0,1/2\) are harmless polynomial limits, not extra new angles. These checks use no tolerances, no geometric subbox masking, and no numerical optimizer. Central evenness handles the other two arms. Since \(\Pi(v)=264/625>0\), homogeneity in the directional vector gives
\[
 A_K-A_E=\frac{(18)_4}{(1+s^2)^7}\int QW_s h.
\]
The sign of \(Q\) and exact support restriction now give strict positivity for every nonzero \(h\). More quantitatively \(\int |Q||h|\le128(A_K-A_E)/(18)_4\). This is a phase-robust two-ray result, not an answer for the unrestricted one-ray raw18 question.

Hand proof and standalone exact BigInt replay. Not Lean-compiled.
