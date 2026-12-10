# Nonvacuous localized measurable repair by any even raw moment of order at least 18
20:30 lane. Actual uniqueness in an explicitly localized measurable comparator class that is provably nontrivial under the old data alone. Not a conclusion for unrestricted raw18.

Use the fixed quartic K and the exact deformed old-switch centres F,G (u=63/32,t=31/32) in `deformed-old-switch-gap-one-tenth.md`. For any \(s\in[18/25,1]\), let \(L=x+s y\). Assume a competitor E has K's four complete old profiles and that \(K\triangle E\) is a.e. contained in the union of the sixteen Euclidean radius-1/10 disks A_z about those particular F/G centres. Then either one of these **one-scalar** additions suffices to determine K a.e. in that class:
- \(\int L^m 1_E=\int L^m1_K\) for any single even integer \(m\ge18\);
- \(\int |L|^p1_E=\int |L|^p1_K\) for any single real \(p\ge90\).

The localized old-feasible class contains a nonidentical measurable competitor: the earlier equal disks of radius 1/500 are inside these sixteen disks. In contrast to a uniform large-gap assumption, this is not an empty class of old impostors. No claim that every old-exact competitor lies in the prescribed localization.

## Exact old profiles force a common nonnegative local mass
The previous rational ball proof shows every disk A_z is strictly on the prescribed side of the true oval, since 1/10<51/500. The disks are disjoint; more strongly, at each old normal the eight projection windows around distinct projected centre levels are disjoint, using the radius bound \(r(|u_i|+|v_i|)\) for normal \((u_i,v_i)\), where r=1/10. Those level windows each contain one F and one G disk's projection. The exact graph has 16 vertices and 32 opposite-sign edges (eight per old view), and it is connected. The standalone replay verifies each strict window gap and graph connectivity by integer/rational arithmetic.

Set h=1_K−1_E. It is nonnegative on the F disks, nonpositive on the G disks, zero elsewhere, and the old pushforwards vanish. Integrate each such marginal over one isolated window: the absolute masses in the two incident disks must agree. Thus every disk carries the same absolute discrepancy mass M≥0 by connectivity. Zero means no discrepancy by fixed signs.

## Uniform high-power sign by centre interval bounds
Split \([18/25,1]\) into 56 intervals of width 1/200. Over a slab S=[s_0,s_1], bound the scalar displacement by \(\rho=r(1+s_1)\). Write
\[
 a_z=\max(0,\min_{s\in S}|L_s(z)|-\rho)\quad(z\in F),\qquad
 b_z=\max_{s\in S}|L_s(z)|+\rho\quad(z\in G).
\]
By exact linear interval computations these enclose every projected value in its positive or negative disk in the appropriate direction. Put \(a=\max a_z,b=\max b_z\). The replay checks at least two F bounds equal a (central pairs), a>b, and tests successive even m starting at 18 with strict \(\sum_F a_z^m>\sum_G b_z^m\). On each slab it reaches an even exponent n≤90 with \(a^n>4b^n\). Thereafter the same strict inequality holds for every real p≥n because \(a/b>1\); hence the F sum, containing two copies of \(a^p\), strictly exceeds the G sum, bounded by \(8b^p\). The exact standalone replay records 56 slabs, 409 strict finite passes, max tail threshold 90. No floating point is used.

Therefore the signed defect of the selected scalar is bounded below by \(M(\sum_F a_z^m-\sum_G b_z^m)\) for the even raw or analogous absolute moment. It is strictly positive if M>0. Matching that scalar implies M=0 and E=K a.e. The calculation is on arbitrary bounded measurable densities in those disks, not only displacements or round disks. Not Lean-compiled.
