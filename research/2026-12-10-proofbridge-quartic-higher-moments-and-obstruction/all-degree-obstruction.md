# All-degree polynomial certificate recognizer and a raw-twelfth obstruction

For the quartic target \(K_0\), give the same four old full Gardner profiles and one added raw moment \(L^m\), with a distinct new normal \(L\) and even \(m\ge4\). The differential-multiplier method supplies a **complete test within the whole polynomial ridge certificate class**, with no a priori degree bound on the old univariate polynomials. For example, at \(m=12,\ L=x-y/2\) the earlier two exact contradictory multiplier signs exclude **every** polynomial sign separator built from those measurements, even allowing old ridge polynomials of arbitrary degree. This is still not a measurable counterexample: nonpolynomial ridge potentials or other mechanisms are not excluded.

## Every homogeneous multiplier matrix is invertible

Return to \(a=3x+y,\ b=x-3y\), where \(Q_4=a^2b^2\). Direct substitution of the four fibre derivative directions gives
\[
 D= (3\partial_a+\partial_b)(\partial_a-3\partial_b)
     (-\partial_a-7\partial_b)(7\partial_a-\partial_b)
 =-21(\partial_a^4+\partial_b^4)-88\partial_a^3\partial_b
   +426\partial_a^2\partial_b^2+88\partial_a\partial_b^3 .
\]
In the factorial-normalized homogeneous monomial basis \(e_i^{(k)}=a^{k-i}b^i/[(k-i)!\,i!]\), multiplication by \(a^2b^2\) sends \(e_i^{(k)}\) to \((k-i+2)(k-i+1)(i+2)(i+1)e_{i+2}^{(k+4)}\). Each derivative monomial of total degree four then shifts the index by minus its \(b\)-derivative count, with no further factor. Thus \(T_k:R_k\mapsto D(Q_4R_k)\) is a constant five-diagonal Toeplitz matrix times a positive diagonal matrix, for **every** \(k\ge0\). The central entry is 426 and the sum of absolute off-diagonals in any row is at most \(2(21+88)=218\). Strict diagonal dominance makes the constant matrix invertible: in a putative zero vector, take a component of maximal absolute value, and the corresponding row makes the 426 term strictly exceed all the others unless it is zero. Therefore \(T_k\) is invertible over the rationals for all \(k\).

## Exact characterization of a polynomial score

Any separating polynomial \(P\) has weak sign change across the smooth true oval on the measured axial enclosure \(D_{\rm geom}\). It vanishes on the entire oval by continuity, and hence \(Q\) divides \(P\), by the elementary quadratic rational nonsquare argument in [oval division](oval-division.md). Write \(P=Q R\). If \(P\) belongs to the linear information spanned by old univariate polynomials and the single raw \(L^m\), then
\[
 D(QR)=c L^{m-4}
\]
for a real scalar \(c\), because \(D\) kills the old ridges and the nonold product \(\Pi\) is nonzero. The highest nonzero homogeneous term of any \(R\) cannot be killed by the leading map \(T_k\) just proved invertible. Thus \(c=0\) would imply \(R=0\), whereas \(c\ne0\) forces \(\deg R=m-4\) exactly: arbitrary larger old degrees cannot occur in a separator. After scaling to \(c=1\), descending homogeneous elimination gives precisely one \(R\), the recurrence in [eighth and tenth construction](eight-ten.md); all odd pieces vanish by the same uniqueness and the RHS parity. Conversely the differential kernel in each degree is the four old powers, with lower degrees automatically old, so this recurrence always returns a polynomial integrable from the specified data.

Consequently a nonzero separating polynomial exists **iff** this uniquely normalized \(R\) has one weak sign throughout the axial enclosure (either orientation after scaling). Necessity follows from the strict \(Q\) signs and continuity on the null oval; sufficiency follows since a nonzero polynomial has a null zero set, so the correct sign is strict almost everywhere. For rational or effectively algebraic \(L\), rational/algebraic elimination builds \(R\), and real quantifier elimination on the bounded rectangle decides the universal sign condition. This is a terminating test for this certificate class, not a decision algorithm for arbitrary measurable uniqueness.

At \(m=12,L=x-y/2\), the exact rational \(R\) in the companion replay is negative at \((0,0)\) and positive at \((1,1)\), both strictly interior. Thus the all-polynomial certificate fails with no degree limit. The same algebraic framework underlies the positive eighth, tenth, and listed later-angle certificates; it does not assert that this obstruction transfers to nonpolynomial ridge functions, or settle Gardner 2.8. No Lean run.

**Open-angle robustness.** The same all-degree polynomial obstruction holds for every normalized twelfth-order slope \(s\in[-3/5,-2/5]\) with \(L=x+s y\), not just the middle point. The exact rational univariate polynomials \(-R_s(0,0)\) and \(R_s(1,1)\) already have strictly positive Bernstein coefficients on this entire interval, independently selected in [check-later-angles.js](check-later-angles.js) (one node, no subdivision in each sign test). This angular interval concerns absence of polynomial certificates; it still does not give a measurable competitor with the exact high moment.
