# All centrally symmetric strict hexagons: degree-five odd tangent and degree-eight local inverse

**New scope.** Let \(K_0\) be any strictly convex centrally symmetric hexagon, with no affine-reflection assumption, and let the four measured normal lines be the original Gardner set \((1,0),(0,1),(2,1),(-1,2)\). Its opposite-equal vertex-velocity subspace is determined by the actual directional moment derivatives through degree five. Consequently, at every such reference, the directional moments through degree eight give a local pairwise Hausdorff Lipschitz inverse for unrestricted nearby strict hexagons. This last step uses the earlier strict-hexagon degree-nine tangent injectivity theorem for those four fixed rays; no assumption about ties, projected gaps, or anchors is added. This is a universal local upper bound on central references, not a universal exact cutoff or a claim for all noncentral references.

## 1. Reduction to one difficult coefficient locus

Put the reference center at the origin. For an actual moment derivative \(L_d\), the linear reflection operation \((Jh)_i=-h_{i+3}\) satisfies \(L_d(Jh)=(-1)^dL_d(h)\). It acts as minus the identity on opposite-equal velocities, so their only measured rows are the odd ones. Choose two successive vertices as a basis and relabel, using either cyclic orientation as convenient. In those affine coordinates the six vertices have the form
\[
 (1,0),(0,1),(-a,b),(-1,0),(0,-1),(a,-b).
\]
Successive center-to-vertex vectors are a basis, and the third point satisfies \(a,b>0\) by the radial order about the interior center. Strictness says
\[
 p=a+b-1>0,\quad q=1+a-b>0,\quad r=1-a+b>0.
\]
The three values \(p,q,r\) are exactly the three consecutive-turn determinants, one per opposite pair. Cyclic relabeling and reversal induce all permutations of those opposite pairs; changing the coordinate basis multiplies all turn determinants by the same positive factor. Thus we can arrange \(p\ge q\ge r\) and recover
\[
 a=(p+q)/(q+r),\qquad b=(p+r)/(q+r).
\]
The directions in these coordinates are projectively equivalent to Gardner's quartet.

The companion exact replay forms the full degree-one and degree-three moment derivative coefficient matrix \(M(a,b)\) on opposite-equal velocities, two coordinates for each of the first three vertices. Its six rows are ordered by degree and descending powers of the first angular coordinate. The edge integration is exact: on edge \(p_i p_{i+1}\) with displacement \((dx,dy)\) and levels \(\ell_i,\ell_{i+1}\), integrate the product of \(((1-s)\ell_i+s\ell_{i+1})^d\) with the interpolated normal velocity \((1-s)(dy\,h_{ix}-dx\,h_{iy})+s(dy\,h_{i+1,x}-dx\,h_{i+1,y})\). The weights of \(\ell_i^{d-k}\ell_{i+1}^k\) are respectively \((d-k+1)/((d+1)(d+2))\) and \((k+1)/((d+1)(d+2))\).

Four distinct projective directions determine every binary homogeneous form of degree at most three. The odd measured degree-one and degree-three kernel is therefore the kernel of \(M\). The exact determinant calculation in the replay says that, apart from the nonzero strict factors \((a-b-1),(a-b+1),(a+b-1),(a+b+1)\), its zero set is
\[
 40s_1^4s_2-360s_1^3s_3-48s_1s_2s_3-16s_3^2=0,
 \qquad s_j=e_j(p,q,r).
\]
Away from this locus, there is no odd tangent kernel. Normalize \(p+q+r=1\) on the locus. Its identity becomes
\[
 \frac1p+\frac1q+\frac1r
 = 9+\frac{6s_2+2s_3}{5}
 \le 9+\frac{2+2/27}{5}<10.
\]
For any one of the three variables \(u\), the left side is at least \(1/u+4/(1-u)\). The inequality \(1/u+4/(1-u)<10\) is equivalent to \(1/5<u<1/2\). From the sorted form and recovery formulas above, the complete determinant-zero strict locus is covered by \(1\le b\le a<8/5\).

## 2. Exact interval certificate covers the entire possible singular locus

Let \(H\) be the vector of signed cofactors of row zero in \(M\). On its determinant-zero set it is in the nullspace. The certificate verifies that the last component of \(H\) is nonzero at every unresolved box that can contain a point of the determinant-zero set, hence this matrix has rank exactly five there. This gives one candidate velocity line on every such box.

Form its degree-five homogeneous derivative polynomial \(B_5(U,V)\) by the same exact edge integration. Use the nonsingular angular chart \(U=1-w/2,V=w\); its pole is the original angular slope \(-2\), not a geometric singularity. In every kept shape box the replay verifies:
1. The coefficient of \(w^5\) never vanishes, so there is no projective root at that chart's infinity.
2. Five mutually disjoint rational \(w\) intervals each enclose a distinct real zero, by strict opposite endpoint signs uniformly on the whole shape box. By degree five these are all roots.
3. For every sorted four-subset of the five intervals, exact interval arithmetic bounds its cross ratio strictly between \(7/5\) and \(4\). For \(w_1<w_2<w_3<w_4\) the convention is \((w_3-w_1)(w_4-w_2)/((w_3-w_2)(w_4-w_1))\).

The Gardner quartet's two possible cyclically sorted cross ratios are \(5/4\) and \(5\), both excluded. Consequently no nonzero velocity on the rank-one odd candidate line can make \(B_5\) zero on all four measured angles.

For the exhaustiveness audit: shift \(a,b\) by \(5/4\), start with the full rational box \([-1/4,7/20]^2\), and split at exact dyadic midpoints along the longer side. A box is closed only when entirely outside \(a\ge b\), when its exact invariant polynomial enclosure excludes zero, or when all three checks just described pass along with the nonzero cofactor check. All children jointly cover the parent, including edges. Interval arithmetic uses integers with a scale \(2^{100}\) and outward floor/ceiling on products of rational enclosure endpoints. Numerical root values are not accepted evidence: the script proposes rational angular brackets and checks signs and cross-ratio bounds by exact arithmetic. Failing any check triggers further subdivision or explicit failure at the depth cap. Thus a completed replay certifies the continuum; it is not a finite sample of shapes. Tight enclosure of the angular endpoint form first combines the coefficients in the angular variable at the rational endpoint and then encloses the resulting single bivariate polynomial.

## 3. The universal degree-eight local consequence

In the measured degree-eight kernel at a central reference, the odd and even reflection components are annihilated separately. The odd component is zero by this result already through five. For the even component, its degree-nine derivative vanishes automatically by parity, in addition to all the measured degrees through eight. The prior fixed-four degree-nine tangent injectivity theorem for all strict hexagons therefore kills this even component. See [Hexagon Lipschitz Stability](https://github.com/Sodelin/Research-Commons/blob/feac017029e6da4fb5e662f8bcf5d78efc9ba6f0/research/2026-12-10-proofbridge-strict-polygons-and-cycle-overhead/Hexagon-Lipschitz-Stability.md). This is a dependency only for the even step, not for the new odd-value theorem.

Finally, vertex-coordinate moments are smooth throughout the open strict sextuple chart, even at tied projections. An injective derivative has least singular value \(>0\); in a small convex coordinate ball the derivative differs from its reference value by less than half that quantity. Integrating along line segments gives a lower Lipschitz bound on the data difference, and Hausdorff distance is bounded above by matched vertex distance. For nearby strict hexagons, expose each reference vertex and put it in a separate small neighborhood to match cyclic labels. This gives the claimed local pairwise stability with arbitrary strict nearby competitors. No Lean kernel claim is made for the interval calculation.

**Final deterministic replay receipt.** The supplied version uses no floating-point arithmetic or NumPy, including for choosing candidate angular brackets: exact integer evaluations and bisection propose them. It completed with 40 boxes excluded by order, 4,846 by invariant sign, and 3,149 verified by cofactor and quintic brackets; maximal depth 25. Source SHA-256: ac013658458a15cf8284874122368f1a365496a6c1763e46c93a1dd606dad23b.
