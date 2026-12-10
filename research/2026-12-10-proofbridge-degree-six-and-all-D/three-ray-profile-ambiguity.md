# Exact three-ray local ambiguity in strictly convex centrally symmetric hexagons

Any three distinct fixed projective normal lines admit pairs of **distinct strict central hexagons with exactly equal full X-ray profiles**, arbitrarily close to an affine-regular reference. This is stronger than the companion off-reflection first-order obstruction; it does not replace that result at the non-reflective reference.

Because any ordered triple of distinct real projective lines is projectively equivalent to any other, it suffices to use normal linear forms \(x,y,x-y\). For a small real parameter \(t\), let \(P_t\) have cyclic vertices \(A_t,B_t,C_t,-A_t,-B_t,-C_t\), where
\[
 A_t=(2,1-t/2),\quad B_t=(1+t/2,2),\quad C_t=(-1+t/2,1+t/2).
\]
At \(t=0\), \(C_0=B_0-A_0\), so \(P_0\) is an invertible linear image of the regular hexagon. In fact \(C_t=B_t-A_t\) for every \(t\), so the nearby polygons also are affine-regular. All 20 strict ordered triple determinants at \(t=0\) are positive; strictness persists for small \(|t|\). The hexagons \(P_t,P_{-t}\) are distinct for nonzero small \(t\), since \(A_t\ne A_{-t}\) and both remain the unique vertex in a neighborhood of \(A_0\).

Each of the three projected vertex multisets, with signs, is
\[
 \{\,2,-2,1+t/2,-(1+t/2),1-t/2,-(1-t/2)\,\}
\]
and is unchanged by \(t\mapsto -t\). Signed fan integration gives
\[
 \operatorname{area}(P_t)=9+\tfrac34 t^2,\qquad
 6\!\int_{P_t}(U x+V y)^2\,dx\,dy
 =\frac{5(t^2+12)^2}{16}(U^2+UV+V^2).
\]
Both are even in \(t\); the standalone replay verifies them by exact polynomial arithmetic and checks the three projection multiset permutations.

For any strict central hexagon and any fixed direction, its even directional moment series
\[
 \mathcal F(s)=\sum_{k\ge0}\binom{2k+2}{2}\mu_{2k}s^k
 =\frac{S+B s}{(1-sX^2)(1-sY^2)(1-sZ^2)}
\]
was proved by fan integration in the [universal even-six note](central-four-ray-degree-six.md); the coefficient of \(s^2\) in the numerator cancels by the linear determinant identity on the three consecutive vertex vectors. Therefore, once the signed projection multiset is given, the denominator is fixed and area \(S\) and second moment determine the numerator. The displayed equalities for \(P_t,P_{-t}\) prove equality of all even directional moments for the three chosen rays; all odd moments vanish by central symmetry. Compactly supported projection measures are determined by all their moments, by density of polynomials in continuous test functions on a common bounded interval. Hence the projected densities agree almost everywhere; here they are continuous because no adjacent levels coincide for sufficiently small \(t\), so the actual chord profiles agree everywhere. An invertible affine map transports this exact equality to any prescribed triple of projective normal lines by the change-of-variables formula.

This is a constructive local noninjectivity example for three rays within the strict central class itself. No claim of prior-work novelty is made. It gives a stronger obstruction at an affine-regular reference than the companion non-reflective lower example, where only first-order profile cancellation was asserted.
