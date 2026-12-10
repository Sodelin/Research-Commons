# Degree-five local stability off the central locus at two perfectly paired projections

A **perfectly paired** projection of a strict hexagon is one whose six projected vertices occupy exactly three levels, with two vertices per level. Suppose a strict hexagon has two such projections among a fixed menu of four distinct projective normal directions. If the hexagon is not centrally symmetric, then the actual directional moments through **degree five** in that menu give a local Lipschitz inverse in Hausdorff distance. The reference is constrained, but strict nearby competitors need not preserve any ties, reflections or grid structure. No additional angular assumptions are needed; in particular this applies to the original Gardner quartet. For one noncentral one-parameter subfamily the cutoff five is exact, even if all directional moments through degree four are given.

## Normal form and actual first variations

Put the two perfectly paired normals on the \(x,y\) coordinate axes by an invertible affine map. Normalize the extreme projection levels of each coordinate to 0 and 1, and let the intermediate levels be \(u,v\in(0,1)\). The six vertices occupy a \(3\times3\) grid with exactly two occupied positions per row and per column, so the three missing grid points are a permutation. The center grid point cannot be occupied at a strict hexagon: if it were, the missing permutation would contain exactly one corner. Reflect axes so this corner is \((1,1)\); the two other missing positions would be \((0,v),(u,0)\). Then the center \((u,v)\) lies strictly between \((1,v)\) and the point \((0,v)\) of the boundary segment joining the occupied corners \((0,0),(0,1)\), and is not extreme. Thus the missing positions form one of the two diagonals. After a reflection and cyclic matching the occupied vertices are, in counterclockwise order,
\[
 A=(u,0),\quad B=(1,0),\quad C=(1,v),\quad
 D=(u,1),\quad E=(0,1),\quad F=(0,v).
\]
These are strictly convex for all \(0<u,v<1\). Comparing opposite vertex sums shows central symmetry exactly at \(u=v=1/2\).

A projected first variation at either perfectly paired normal is a signed measure whose interior density is affine on the two open projection intervals and has at most two atoms (on the support endpoints). Such a measure is zero if its moments of orders 0 through 5 vanish: a nonzero density has at most three sign changes, so choose a sign-detecting polynomial of degree at most three and multiply by the nonnegative linear factor for each atomic endpoint to kill those atoms while preserving the interior sign. A pure atomic measure is detected by degrees 0 and 1. This uses actual first variations from the boundary formula, not a spline approximation across ties.

Let \(h=(x_A,y_A,\ldots,x_F,y_F)\) be vertex velocities, with \(\rho=v/u\) and \(\kappa=(1-v)/(1-u)\). The common kernel of the **complete first variations in the two perfect views** has the following exact two-dimensional parametrization:
\[
\begin{array}{c|cc}
 & h_x&h_y\\
A&\alpha&\beta\\
B&\alpha+\beta/\rho&-\beta\\
C&-\alpha-\beta/\rho&\kappa\alpha+(\kappa/\rho-1)\beta\\
D&-(\rho/\kappa)\alpha&\beta+\rho\alpha\\
E&\beta/\kappa&-\beta-\rho\alpha\\
F&-\beta/\kappa&-\rho\alpha+(\rho/\kappa-1)\beta
\end{array}
\]
Indeed, the two support atoms give sums \(x_B+x_C=x_E+x_F=0\) in the \(x\)-view and \(y_A+y_B=y_D+y_E=0\) in the \(y\)-view. In the \(x\)-view, vanishing of the two affine cell densities gives
\[
 y_E=y_F+\rho x_F,\quad y_D=y_A+\rho x_A,\quad
 y_D+\kappa x_D=y_A,\quad y_C+\kappa x_C=y_B.
\]
In the \(y\)-view it gives
\[
 x_B=x_A+y_A/\rho,\quad x_C=x_F+y_F/\rho,\quad
 x_C+y_C/\kappa=x_F,\quad x_D+y_D/\kappa=x_E.
\]
For example the vertical graph velocity on a boundary edge of slope \(s\) relative to \(x\) is \(h_y-s h_x\), linearly interpolated between its endpoints; the density is the difference of the top and bottom graph velocities. This gives exactly the listed cell equations (and the analogous horizontal ones). Solving in order from \(x_A=\alpha,y_A=\beta\) yields the table, and direct substitution verifies all equations. 

## Four-view degree-five proof and exact diagonal lower bound

Let \(\dot M_d(U,V)\) be the actual degree-\(d\) area moment derivative along the displayed tangent, for angular covector \((U,V)\). The attached exact replay uses integration of linearly interpolated outward edge velocities; in monomials \(t_i^{d-k}t_{i+1}^k\) the two edge endpoint weights are \((d-k+1)/((d+1)(d+2))\) and \((k+1)/((d+1)(d+2))\). It proves
\[
 \dot M_2(U,V)=\tfrac13UV(u-v)(\alpha v+\beta).
\]
Four distinct normal lines determine every homogeneous form of degree at most three. If \(u\ne v\), the zero mixed quadratic gives \(\beta=-\alpha v\). The resulting cubic is
\[
 \dot M_3=\frac{\alpha v(u-1)}{20}\,UV(UQ-VR),\qquad
 Q=v(2u^2-2u+1)-(u-1)^2,\quad R=u(2v^2-2v+1)-(v-1)^2 .
\]
A nonzero tangent would require \(Q=R=0\), or \(v=f(u),u=f(v)\) for \(f(x)=(1-x)^2/(2x^2-2x+1)\). But
\[
 f(f(u))-u=
 \frac{-u(u-1)(2u-1)(u^2-u+1)}
 {2u^4-4u^3+6u^2-4u+1},
\]
whose only interior zero is \(1/2\), contradicting \(u\ne v\).

For \(u=v=w\), write \(P_0=-w^2(w^2-10w+10)/20\) and \(P_1=-(2w^4-4w^3-4w^2+6w+1)/20\). Then
\[
 \dot M_3=UV(U-V)(P_0\alpha+P_1\beta),\qquad P_0\ne0.
\]
On its remaining one-dimensional kernel take \((\alpha,\beta)=(P_1,-P_0)\). The entire quartic derivative is zero, whereas the quintic is
\[
 \dot M_5=
 -\frac{w^2(w-1)^2(2w-1)(2w^2(1-w)^2+20w(1-w)+5)}{840}
 UV(U-V)(U^2-UV+V^2).
\]
If \(w\ne1/2\) the scalar factor is nonzero, and the real angular roots are exactly the two perfect normals and the one additional line \(U=V\). Two further distinct normals therefore kill the remaining tangent. At \(w=1/2\) the reference is affine regular, outside the noncentral claim; the separate central theorem gives the degree-six original-menu bound there.

This establishes injectivity of the degree-five derivative for the specified noncentral references. The ordinary strict vertex-chart argument gives the stated local pairwise Lipschitz estimate for unrestricted strict nearby competitors, including untied ones. In particular the full-rank property persists in an open neighborhood of each such reference; it is not a stability theorem only within the grid subfamily.

On the noncentral diagonal \(u=v=w\ne1/2\), the displayed nonzero tangent annihilates every mixed moment derivative through degree four, not merely the measured directions. Use the two polygon perturbations with velocities \(t h,-t h\): every such moment difference is \(O(|t|^3)\) by polynomiality and cancellation of the first derivative and even powers. An exposing unit direction not orthogonal to some displaced vertex gives Hausdorff separation \(\Omega(|t|)\). Thus degree five is exact for the specified four-ray menu at those references, and even a pairwise Hölder inverse of exponent \(>1/3\) from **complete** degree-four moments is impossible. This does not assert that exponent \(1/3\) suffices or that complete full profiles are ambiguous.

## Three-view supplement within the same grid chart

If only one additional nonaxis view is used, the same formulae give a complete degree-five tangent classification at noncentral grid shapes:
- If \(u=v\ne1/2\), degree five suffices except for the third normal \(U=V\), where the entire two-dimensional perfect-view nullspace survives every order through five.
- If \(u\ne v\), degree five suffices except precisely when the third normal is \([U:V]=[R:Q]\) and at least one of \(u=1/2,v=1/2,u+v=1\) holds. Indeed the nonzero cubic kills all other third directions after \(\beta=-\alpha v\). At \([R:Q]\) the quartic is proportional, with the exact nonzero scalar indicated in the replay, to
\[
 \alpha v(u-1)(u-v)(2u-1)(2v-1)(u+v-1)
 (uv-u+1)(uv-v+1)RQ.
\]
The factors \(uv-u+1\) and \(uv-v+1\) are strictly positive; a nonaxis exceptional normal has \(RQ\ne0\). The degree-five derivative also vanishes on the exceptional shape lines, by the exact factored identity in the replay. These modes are kernels for every finite moment order on the three specified rays: the third view has two interior ties in the respective normals \((2,1),(1,2),(1,-1)\), or is perfectly paired for \(u=v,U=V\). The same sign detector uses degree five or less in each such view, so its complete signed first variation vanishes. This last statement is a tangent/finite-moment result; it does not assume full-profile differentiability in L1 at tied support edges.

**Verification.** The standalone Python 3 + SymPy replay checks both-view tangent constraints, exact symbolic d2, d3, d4, d5 factors and the three-view exceptions. Executed outputs: PASS exact grid tangent and mixed d2,d3 off-diagonal; PASS exact degree-five diagonal noncentral tangent and degree-four obstruction; PASS exact three-view degree-five exceptional directions. No Lean claim.
