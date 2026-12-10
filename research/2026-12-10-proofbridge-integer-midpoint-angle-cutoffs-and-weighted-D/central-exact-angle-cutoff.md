# Universal degree-seven cutoff above the central six-moment obstruction interval

## What this closes

For every strict centrally symmetric reference hexagon, the odd tangent (opposite vertices with equal velocities) is detected by actual directional moments through degree seven in **any four distinct projective normal directions**. This eliminates the finite candidate exceptions of the [earlier algebraic half-step](central-degree-seven.md). Combined with the independent even degree-six classification and the connected angle obstruction, the exact **universal worst-reference** local Lipschitz cutoff for unrestricted nearby strict hexagons is:
- **No cutoff, even complete profiles can be exactly ambiguous**, if the larger cyclic cross ratio is in \(\{2,3,4\}\).
- **Seven**, if that ratio belongs to the single closed additional obstruction interval \([L_*,H_*]\).
- **Six**, otherwise.

The exact implicit algebraic endpoints are defined in the [companion connected-obstruction proof](central-connected-obstruction.md); present bounds are \(5/2<L_*<2.5923<2.6392<H_*<8/3\). This does not identify the minimal polynomials of the endpoints, nor claim the same cutoff at every individual shape for a given angle menu.

## Odd tangent algebra reduction

Center and normalize the strict central reference, using vertices \((1,0),(0,1),(-a,b)\) and their opposites, and sort positive turning determinants as in the earlier all-central odd proof. Its actual direction-dependent coefficient matrix \(M\) in degrees 1 and 3 is determined by four distinct normals. Its strict singular locus is \(D(a,b)=0\), with the degree-six primitive turn invariant \(D\), and the sorted singular shapes lie in \(1\le b\le a<8/5\). Both facts are from the earlier proof and its exact algebra. At nonsingular points those low degrees already detect the odd velocity.

On the singular locus, take the signed cofactors of row zero as \(h\). The exact cover verifies its last cofactor is nonzero on every accepted shape box; with \(D=0\), it then spans the one-dimensional odd low-moment kernel. Form \(F=B_5\) and \(G=B_7\) by the exact boundary differentiation formula, in the fixed angular chart \(U=1-z/2,V=z\). The source recomputes all shape coefficient polynomials and the determinant identity. It works directly with actual polygon directional moment derivatives, including collided directions by polynomial continuation across ties.

To rule out four common angular roots it is enough to prove that **at least two of the five distinct projective roots of \(F\) are not roots of \(G\)**. The exact rational-box cover verifies this. Five disjoint closed rational angular brackets with opposite endpoint signs for \(F\) and its nonzero leading coefficient ensure all its roots are present, finite, and simple on each accepted shape box.

## Exact sign certification for \(G\) at two bracketed quintic roots

The subtle point is cancellation: evaluating the degree-seven polynomial by ordinary interval Horner near a quintic zero is overly conservative. Instead use the freedom to subtract trial multiples of two polynomials that are already zero at the target pair. On one shape box and one chosen angular root bracket \(I\), choose a rational angular anchor \(z_0\in I\) from integer bisection and trial rational scalars \(c,e\) from midpoint approximations. Then certify the sign of
\[
 P(a,b,z)=G(a,b,z)-cF(a,b,z)-eD(a,b)
\]
throughout that shape box and angular bracket. When \(D(a,b)=0\) and \(F(a,b,z)=0\), this sign is exactly the sign of \(G\). The trial \(c\) is chosen to reduce the angular first derivative, and \(e\) to reduce the initial variation transverse to the determinant curve. No accuracy claim about the trial coefficients is needed: they are exact rational numbers and the proof checks the resulting sign by rigorous enclosures.

For the interval radius \(\delta=\max_{z\in I}|z-z_0|\), bound the constant term \(P(a,b,z_0)\), the angular first derivative \(P_z(a,b,z_0)\), and the second derivative on the entire box and bracket. The constant and linear coefficient bounds are obtained by **combining the shape monomial coefficients first** before taking interval ranges, retaining the intended cancellation. The second derivative is bounded conservatively from absolute coefficient sums at the maximal absolute angular endpoint. The strict test is one-sided:
\[
 \underline{P(a,b,z_0)}>
 \delta\,\sup|P_z(a,b,z_0)|+\frac{\delta^2}{2}\sup|P_{zz}|,
\]
or the corresponding negative upper bound. Taylor's theorem then proves the required sign. In the replay this formula is multiplied by positive integer denominators; no floating-point operations or NumPy are used, including when choosing the trial anchor and brackets. Shape enclosures are exact outward fixed-point interval products at scale \(2^{100}\), with all comparisons rational or integer.

The whole rational shape cover starts at \([1,8/5]^2\), uses midpoint subdivision, and only closes boxes by the order inequality \(a<b\), by rigorous determinant sign exclusion, or by the nonzero cofactor + simple quintic brackets + two above sign certificates. Failed checks cause subdivision or explicit failure at the cap. Endpoints and edges are covered. Thus no near-degenerate shape, angular sample argument, or numerical gcd is being used.

Every singular odd null velocity is a multiple of the one certified, and its quintic and septic have at most three common projective roots. No quartet of distinct measured normals can kill both. This proves the universal odd degree-seven result.

## Consequence and scope

For \(\lambda\notin\{2,3,4\}\), the earlier even-only classification kills the even tangent through degree six at every strict central reference. The two parity blocks separate at the reference, so the combined degree-seven derivative is injective on all strict nearby vertex coordinates; the standard local derivative integration argument gives a pairwise Lipschitz estimate without asking competitors to be central. The exact connected degree-six obstruction theorem then gives the stated sharp worst-reference cutoff inside and outside its interval. The lower six bound at affine regular references also holds for all angles and lower moments. The classical excluded angle ratios are actual complete-profile ambiguities, not only derivative failures.

**Exact replay:** Python 3 + SymPy and the standard library only. The deposited source SHA-256 is d527155e9e47939a5767892f973fda6e08e50e2dbbbc633b12fc93e8af06aa23. Its executed final receipt was PASS exact interval cover [35, 2416, 1613] depth 24 (order-excluded, determinant-excluded, two-root checked). No Lean or new prior-work novelty claim is made.
