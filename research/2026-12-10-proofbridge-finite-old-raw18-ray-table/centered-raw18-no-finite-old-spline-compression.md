# Any finite old-spline compression plus centered raw18 has an actual wrong tie

Let \(K\) be the fixed quartic \(a=3x+y,b=x-3y,A=21/2,Q=(A^2-a^2)(A^2-b^2)-100\) on its true inner branch. The four old normals are \(x,y,2x+y,-x+2y\). Fix **any new normal \(L\)** and centered raw eighteenth moment. Choose any finite old measurement bank of the form
\[
 E\longmapsto \int f_j(\ell_j)1_E\,dx\,dy,\qquad
 \ell_j\text{ old},
\]
where every \(f_j\) is piecewise polynomial with finitely many real break levels, arbitrary degree and arbitrary jumps. This includes finite selections of bins, old polynomial moments of any degree and mixtures of them.

**Theorem.** There is an actual wrong bounded measurable \(E\) matching the whole finite bank and the centered raw18. More strongly, for each chosen \(L\) there are two fixed, arbitrarily small disjoint boundary disks of \(K\), chosen **independently of the finite bank**, in whose union one may confine all disagreement. The construction uses smaller subdisks to avoid that bank's knots. Each disk alone can host a wrong actual indicator matching the finite bank with one of the two opposite normalized raw18 signs. One can take a centered raw18 tie with nonzero disagreement in both disks, and with equal exchanged areas within each disk. The same proof applies to centered raw20 by the exact opposite boundary-sign certificate at that order.

This is **actual nonuniqueness for the finite compression**, not merely failure of a proof class. It does not give an impostor with the complete old profiles. Indeed the disks can be chosen so that just two of the complete old profiles already exclude any nonzero switch supported in their union, irrespective of raw18. Thus the distinction cannot be removed by saying the finite bank had high degree, very many bins, or fine knots.

## A one-patch finite-bank lemma

Let \(U\) be a small open disk crossing a true smooth boundary arc, whose closure avoids all break lines for the finite bank. On \(U\), the scalar feature vector \(F\) is a vector of polynomials, each individually an old ridge polynomial. Write \(\sigma=1\) inside \(K\), \(-1\) outside, and ignore its null boundary. Let \(X\) be the span of the values of \(F\) on \(U\). The compact convex moment image
\[
 C=\left\{\,\int_U F h : 0\le \sigma h\le1\,\right\}\subset X
\]
contains zero in its relative interior. Indeed if not, a supporting hyperplane at zero gives a nonzero \(v\in X\) with \(v\cdot c\ge0\) on \(C\). Testing nonnegative bounded densities on each sign side shows the polynomial \(P=v\cdot F\) has the correct weak sign a.e. on both sides, hence everywhere by continuity off the oval and vanishes on the boundary arc. The irreducible quartic \(Q\) then divides \(P\) by the rational-in-one-coordinate argument in finite-spline-boundary-obstruction.md. But \(DP=0\), where \(D=-2\partial_x^3\partial_y+3\partial_x^2\partial_y^2+2\partial_x\partial_y^3\) kills old ridges; all-degree injectivity of the map \(R\mapsto D(QR)\) in that note gives \(P=0\). This contradicts \(v\in X\) nonzero. Likewise if the feature span is trivial there are no constraints. The supporting-hyperplane argument works even if one first checks that the span of \(C\) is \(X\): a functional zero against all allowed sign-box densities is zero on \(U\) and thus annihilates \(X\).

Choose an opposite nonzero pair of moment vectors in a small ball around zero in \(C\) and average their realizing densities. It is a nonzero allowed \(h\) with all bank scalars zero, since two densities with the same K-sign cannot cancel as functions. If the feature span is trivial take any nonzero allowed density. We may always include the constant old test 1. The indicator purification below yields a wrong actual set if desired.

## Opposite signs and the actual tie

Let \(R_{m,L}\) be the unique polynomial multiplier \(D(QR_{m,L})=L^{m-4}\), for \(m=18\) or \(20\). The exact all-angle boundary witnesses in finite-spline-boundary-obstruction.md and its replay show \(R_{m,L}\) strictly positive on one open true oval arc and strictly negative on another. Pick centers there, also avoiding the finite number of old supporting contacts if desired, and make two disjoint disks of any supplied small diameter, such that \(R\) retains these strict signs. For an arbitrary subsequent finite bank choose inside each disk a boundary point away from its finitely many break lines and an even smaller disk crossing the boundary with no break lines. This is possible because a nondegenerate true oval arc cannot lie in a finite union of straight lines.

Enlarge the bank by the four old polynomial ridge terms in
\[
 QR_{m,L}-\frac{L^m}{(m)_4\Pi(L)}=\sum_{\ell\ {\rm old}} p_\ell(\ell).
\]
The identity follows because the left side is in the polynomial kernel of \(D\), whose degree-by-degree basis is the old powers (homogeneous derivative surjectivity and Vandermonde independence). For each subdisk use the one-patch lemma for the enlarged finite bank and constant test, obtaining a nonzero sign-box disagreement \(h_\pm\). Their normalized raw-moment defects have strict respective signs because
\[
 \frac{\int L^m h_\pm}{\Pi(L)}
   =(m)_4 \int Q R_{m,L} h_\pm
   =(m)_4\int |Q|\,|h_\pm|\,R_{m,L}.
\]
Here \(Q\) has the right K-sign on each small patch, and the oval is null. Purify preserving the chosen raw scalar and positive disagreement if actual indicators are wanted for these separate opposing witnesses. To get the actual tie, mix the two signed box densities in strict convex proportions so the raw value is zero. Nonzero positive-area disagreement remains in both patches, with zero net signed area on each since the constant test was present.

For clarity, finite-bank purification imposes the finite linear tests on \(f=1_K-h\), \(0\le f\le1\), fixing \(f=1_K\) away from allowed patches. For the tie also preserve the patchwise exchanged areas and patchwise signed areas, which are finitely many linear scalars because the sign box fixes the sign of the disagreement. This is a nonempty weak-* compact convex set. A fractional extreme point would have a positive-area uniform slack set, whose partition into more disjoint positive-area pieces than scalar constraints yields nonzero linear-combination marker perturbations preserving all tests and the box, contradiction. Thus an indicator attains the asserted finite data and area. No infinite old profile equalities are assumed in this purification.

## Why full profiles behave differently on the same disks

At the two distinct centers, at most one of the four linearly distinct old projections can coincide. Choose two independent old normals whose levels at the centers differ, and shrink the two fixed disks so that their projected intervals are disjoint in both normals. If a K-sign disagreement supported in the disks had these two full profiles, its restriction to each disk would separately have zero pushforwards in both. In the coordinates of those two normals, the smooth boundary in a sufficiently small disk is a graph of one coordinate over the other (at least one tangent derivative is nonzero). Its signed graph-separator is one arbitrary one-variable function plus a linear function of the other old level. Its pairing with the restricted \(h\) is zero by the full profile equalities, but strictly positive for any nonzero K-sign \(h\) there. This excludes the switch. The graph function need not be a finite polynomial spline, which is precisely what the finite-bank obstruction exploits.

Hand proof plus the previously frozen exact all-angle boundary-sign replay. No unrestricted centered raw18/20 conclusion and no Lean claim.
