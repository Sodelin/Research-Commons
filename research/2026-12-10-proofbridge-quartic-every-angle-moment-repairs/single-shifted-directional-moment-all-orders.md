# One shifted directional power repairs at every order and every new normal

For the fixed quartic \(Q=(A^2-a^2)(A^2-b^2)-100\), \(a=3x+y,\ b=x-3y,\ A=21/2\), let \(K\) be its nonnegative branch inside the two shape strips. Use the four old complete profiles at normals \(x,y,2x+y,-x+2y\). For **each integer \(m\ge4\)** there is a computable \(T_m\) such that for **every new unit normal** \(L=u x+v y\) and any offset \(t\ge T_m\), the single scalar
\[
 \int (t+L)^m 1_E\,dx\,dy
\]
together with the old profiles determines \(K\) among all measurable competitors, a.e. For \(m=18\) one may take \(T_{18}=120\), and either sign of the offset with \(|t|\ge120\) works. This uses only one additional direction, but is a **shifted** moment, not the centered ordinary raw moment. There is no implication for zero offset. In particular the theorem also applies to shifted odd powers despite the centered odd failure.

Here is the proof. On the axial box \(D_0=[-21/5,21/5]^2\) forced by the old profiles, \(Q\) has the sign of \(1_K-1_E\) wherever that difference is nonzero, except on a null boundary. If both shape strips fail, the axial enclosure would fail by \(10x=3a+b,10y=a-3b\); if just one fails, \(Q<0\). Use the operator
\[
 D=-2\partial_x^3\partial_y+3\partial_x^2\partial_y^2+2\partial_x\partial_y^3,\qquad
 \Pi(u,v)=uv(2u+v)(-u+2v).
\]
The polynomial kernel is exactly sums of old ridge polynomials by homogeneous surjectivity and the four-power Vandermonde argument. The multiplication-differentiation recurrence \(D(QR)=J\) has a unique polynomial solution \(R=\mathcal R[J]\) of degree at most \(\deg J\). Indeed the homogeneous maps use \(Q_4=a^2 b^2\). In factorial shape monomial coordinates, their matrices are positive diagonal scalings of Toeplitz matrices with diagonal 426 and total absolute off-diagonal entries at most 218 in each row, as verified in all-degree-polynomial-score-obstruction.md. In addition \(\mathcal R[1]=1/1704\), directly \(D(Q)=1704\).

Let \(n=m-4\). By linearity
\[
 t^{-n}\mathcal R[(t+L)^n]=\frac1{1704}+
 \sum_{r=1}^n \binom nr t^{-r}\mathcal R[L^r].
\]
For each \(r\) use the rational bound \(B_r\) for the supremum of \(|\mathcal R[L^r]|\) over both \(D_0\) and all unit normals, obtained by summing absolute spatial coefficients times \((21/5)^j\) and summing all direction-monomial coefficients (since \(|u|,|v|\le1\)). Each term is from finite triangular algebra, including odd degrees. Pick a rational offset \(T_m\ge1\) such that \(\sum_{r=1}^n\binom nr B_r T_m^{-r}<1/3408\); monotone dominance makes this decision terminate. For \(m=4\) the sum is empty. The exact BigInt replay computes this inequality with \(n=14,T_{18}=120\), without floating point. The normalized multiplier is \(>1/3408\) on the *entire* axial box.

Finally \(D(t+L)^m=(m)_4\Pi(L)(t+L)^n\), so \(Q\mathcal R[(t+L)^n]-(t+L)^m/[(m)_4\Pi(L)]\) is old-ridge. Its old-null integration against \(h=1_K-1_E\) and strict multiplier sign prove uniqueness. For positive \(t\), the moment defect divided by \(\Pi(L)\) is strictly positive for every wrong \(E\), with weighted-disagreement bound
\[
 \int |Q||h|\le \frac{3408}{(m)_4\,|\Pi(L)|\,t^{m-4}}\left|\int (t+L)^m h\right|.
\]
For \(m=18\), \(m-4=14\) is even and the same statements apply to negative offsets using the same absolute coefficient bound. No axial square freezing, polygon mask, or assumption on the competitor's symmetry is needed. Not Lean-compiled.
