# A nonregular central hexagon has exact degree six with four rays but degree four with any fifth

**Claim.** There exists a strict centrally symmetric hexagon reference, neither affinely regular nor on the odd determinant-zero locus, whose local pairwise Hausdorff Lipschitz cutoff for the four Gardner normals is exactly degree six. With any distinct fifth direction added, its cutoff becomes four by the five-ray theorem. This is an actual-moment result with unrestricted nearby strict hexagons, not a claim about full X-rays or arbitrary measurable competitors.

Use the centered normalized strict model with vertices \((1,0),(0,1),(-2,3/2),(-1,0),(0,-1),(2,-3/2)\). Its turn values are \((5/2,3/2,1/2)\); their normalized maximum is \(5/9>1/2\), excluding both the affine-regular and odd determinant-zero cases. An invertible affine linear map will be chosen to place this model in the physical reference coordinates.

The exact signed-triangle derivative replay gives the full even d0,d2 kernel as the two-dimensional span of
\[
 h=(4800,-6180,1480,-500,360,0),\qquad
 k=(-1200,1680,320,-400,0,360),
\]
with the opposite negatives on the last three vertices. Their quartic directional derivatives have coefficient lists in descending powers of \(U\)
\[
F=(-480,2252,-3540,1983,-250),\qquad
G=(-240,-1352,4080,-2838,475),
\]
which are linearly independent.

For every \(t\in[-55/1000,-54/1000]\), the affine-coordinate quartic \((F+tG)(1,V)\) has one real root in each of the four disjoint rational intervals
\[
 (43/100,45/100),\quad (59/100,61/100),\quad
 (114/100,116/100),\quad (555/100,557/100).
\]
Indeed, exact evaluations at both parameter endpoints show common signs \((-,+),(+,-),(-,+),(+,-)\) at the interval endpoints; linearity in \(t\) preserves each sign on the whole parameter interval. The four roots exhaust a nonzero quartic and are simple.

For the usual binary-quartic invariants \(I,J\), the replay evaluates the signs of \(21^3J^2-162^2I^3\): negative at the first parameter endpoint and positive at the second. Thus there is a real algebraic \(t_*\) in between where \(J^2/I^3=162^2/21^3\). To see directly that this is the desired real projective class, a quartet of distinct real projective points can be normalized to \(0,1,\lambda,\infty\) with \(\lambda\ge2\) (cyclic relabeling exchanges \(\lambda\) and \(\lambda/(\lambda-1)\)). For \(UV(V-U)(V-\lambda U)\), the invariants are \(I=\lambda^2-\lambda+1>0\), \(J=(1+\lambda)(2\lambda-1)(\lambda-2)\), so
\[
J^2/I^3=4-27x^2/(x+1)^3,\qquad x=\lambda(\lambda-1)\ge2.
\]
It is strictly increasing for \(\lambda>2\) and equals the Gardner value exactly at \(\lambda=5\). Both \(I>0\) and this ratio are preserved under nonzero quartic scaling and invertible real projective variable changes in the required sense. Therefore pick a real invertible linear map whose transpose sends the original Gardner normal lines to the four roots of \(F+t_*G\). The image of the displayed normalized polygon is the physical reference.

At this reference the nonzero tangent \(h+t_*k\) annihilates all measured derivatives through degree five: even d0,d2 vanish identically, d4 vanishes at the chosen roots, and odd rows vanish by central parity. Moving from the reference in that tangent direction gives measured difference \(O(\varepsilon^2)\) and Hausdorff distance at least \(c|\varepsilon|\) by exposing a displaced vertex. Thus through five no local pairwise Lipschitz estimate holds.

For sufficiency, the odd block is detected by complete degrees one and three from the four rays (its determinant is nonzero). An even velocity in the degree-four kernel must be a multiple of \(h+t_*k\): any nonzero quartic with those same four distinct roots is proportional, and the full quartic map on the d0,d2 kernel is injective. The degree-six derivative of this velocity is strictly positive for its second projective root in the displayed chart \(U=1\), uniformly even for all \(t\) in the parameter interval and all \(V\in[59/100,61/100]\). The exact replay computes the Taylor coefficients about \(V=3/5\) at each parameter endpoint, then bounds by the constant coefficient minus the sum of the absolute nonconstant coefficients times \(100^{-j}\). Both lower bounds exceed 22; linearity in \(t\) proves the uniform statement. Hence the four-ray degree-six tangent is injective. The strict vertex-coordinate chart then gives its local pairwise Lipschitz inverse in the usual way.

The replay uses signed-triangle integration and exact rational polynomial arithmetic. It avoids numerical root fitting and does not assert Lean certification.

All four model projection brackets avoid the possible tied-level slopes `{0, ±1, 4/3, 2, 2/3, 4, 4/5}`, found by equating a pair of levels from `±1, ±V, ±(−2+3V/2)`. Thus this is an untied example.
