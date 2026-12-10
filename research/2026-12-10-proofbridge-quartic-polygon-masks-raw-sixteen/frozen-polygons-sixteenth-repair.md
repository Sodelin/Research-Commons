# Any old-direction inscribed polygon freezes two regions; actual raw degree-16 repair in two slope ranges
Hand proof plus exact BigInt geometry and positivity replay; measurable, not just a polynomial-score-class result.

For the fixed quartic K and four old normals x,y,p=2x+y,q=-x+2y, add one raw degree-16 moment from L=x+s y, or any equivalent normal after rescaling and quarter-turn. The five data determine K up to area-zero difference among all measurable sets whenever
\[
 s\in[-1/100,1/8]\setminus\{0\}\quad\text{or}\quad s\in[13/20,89/100].
\]
These intervals do not include the second old chart slope 1/2. No m16 assertion at other inclinations, and no actual uniqueness or failure assertion at degree 18.

## 1. General convex polygon freeze
Let an inscribed convex polygon P have at least three distinct vertices on a strictly convex oval, with every edge parallel to one old fibre direction. Orient each edge halfspace H_j to contain P. Number its exterior violations by
\[
 N_P(z)=\sum_j 1_{\{z\notin H_j\}},\qquad C_P=1-N_P .
\]
In K no point violates two edge halfspaces. To see this, the K-cap cut by any edge is on the boundary arc between its consecutive vertices, the arc containing no other polygon vertex. Strict convexity implies each such line meets the oval exactly in its two edge endpoints, and these open cap arcs are disjoint. The cap is in every other edge halfspace: slice it by a line parallel to its chord so that both endpoints of the slice of K belong to its own cap arc, hence to all other halfspaces. Convex combinations give the claim; the edge or tangent limits make no difference. Every point outside K is also outside the intersection of all H_j, which is P. Thus C_P≥0 on K, C_P≤0 off K. It is an old ridge sum, including its constant. For any exact-old E, \(\int C_P(1_K-1_E)=0\) by the marginal identities, but the integrand is nonnegative. Therefore disagreement is excluded a.e. inside P and wherever at least two edge halfspaces are violated. The only remaining sites have precisely one violation for **every** available inscribed polygon, ignoring their finite boundary lines. This lemma applies independently of the quartic.

## 2. Exact ten-polygon mask
Keep \(a=3x+y,b=x-3y,A=21/2,Q=(A^2-a^2)(A^2-b^2)-100\), with true shape square \(|a|,|b|<A\). The two measured pairs give the physical square \(\max(|x|,|y|)\le r\) and the oblique square \(\max(|p|,|q|)\le t\). Their corner equations are \(Q(r,r)=0\) and \((A^2-36t^2/25)(A^2-64t^2/25)=100\), respectively. Their true-branch thresholds obey exact brackets
\[
  2.6106<r<2.6107,\qquad 6.5019<t<6.5020.
\]
The script checks strict opposite signs, both ends in the required inner shape region, and the positive radial product is decreasing. Each square has four corners on the oval by quarter-turn.

For the eight triangles, start with a horizontal line y=h, its left and right true chord vertices \(A_h=(\lambda,h)\), \(B_h=(\rho,h)\) with \(\lambda<\rho\), and take one of the following candidate third vertices:
\[
 D_1=\left((4\lambda+\rho)/5,h+2(\lambda-\rho)/5\right),\qquad
 D_2=\left(\rho,h+(\rho-\lambda)/2\right).
\]
For the first triangle its other two edges lie along p and q fibres: \(p(D_1)=p(A_h)\), \(q(D_1)=q(B_h)\). The outward-signed halfspaces can be written
\[
 y\le h,\qquad -p\le-(2\lambda+h),\qquad -q\le\rho-2h .
\]
For the second they are the x and q fibres, with \(x(D_2)=x(B_h)\) and \(q(D_2)=q(A_h)\); the halfspaces are
\[
 -y\le-h,\qquad x\le\rho,\qquad q\le2h-\lambda .
\]
The strict side choices follow from \(\lambda<\rho\) and the displayed formulas, so all three vertices of each triangle are distinct.

The following exact initial rational intervals are decimal notation, not floating computation:
| Base | h | left chord x=λ | right chord x=ρ |
|---|---|---|---|
| 1 | [-1.22299,-1.22298] | [-3.0779,-3.0778] | [3.8777,3.8778] |
| 2 | [-2.37669,-2.37668] | [-2.6903,-2.6901] | [3.2821,3.2822] |

In each case the left and right brackets have strict opposite Q signs uniformly in h by rational interval evaluation, with the entire boxes inside the shape square. Thus each determines a unique true boundary root, continuously in h (uniqueness in a compact bracket plus continuity suffices). Interval evaluation proves the third vertex always remains in the inner shape square for these brackets. At each of the two rational endpoints h, refine both horizontal roots by 30 exact bisections. Interval evaluation then verifies strict opposite signs of Q(D_j) at the two h endpoints, so the intermediate value theorem produces an actual inscribed triangle with all specified guards. No root approximations alone are used as existence evidence, and uniqueness of the root h is not needed. The two triangles and their quarter-turns are eight certified polygons.

## 3. Exact positivity on remaining disagreement support
Exact profiles force E into \(D=[-21/5,21/5]^2\) and also \(|p|,|q|\le42/5\), by the shape square. No false Q-positive outer branch lies in D, as noted in the m12/m14 forced-square proof. The first square reduces to two positive arm boxes and their simultaneous negatives. For the positive horizontal arm the outer rational box is \([2.6106,21/5]\times[-2.6107,2.6107]\); for the positive vertical arm swap coordinates. All polygons occur with their simultaneous negatives, and the multiplier is even under simultaneous negation, so the two boxes suffice.

Use the previous exact polynomial recurrence to get the unique multiplier R for \(\mathcal D(QR)=(x+s y)^{12}\) (this is m=16, with R of degree 12). Thus \(QR\) is an old ridge polynomial sum plus \(L^{16}/((16)_4\Pi)\). The companion `frozen-polygons-sixteenth-repair-replay.js` is standalone, generates all ten exact guard sets, and checks tensor Bernstein positivity on the retained cells. An interval cell can be discarded only by a guaranteed rule: its oblique projection is entirely outside an old bounding strip, or, for one polygon, the whole cell is strictly within all its edge halfspaces, or it is strictly outside at least two. Each comparison uses interval endpoints enclosing the unknown exact thresholds with correct orientation, so no possible disagreement is discarded. All retained terminal boxes have strictly positive Bernstein coefficients for R. Dyadic splitting is cyclic by axis order [x,y,x,y,s], and all decisions use BigInt exact rational arithmetic.

| Slope range | Arm | Total nodes / max depth | Strictly positive leaves | Masked leaves |
|---|---|---:|---:|---:|
| [-1/100,1/8] | horizontal | 39/14 | 13 | 7 |
| [-1/100,1/8] | vertical | 109/14 | 30 | 25 |
| [13/20,89/100] | horizontal | 211/24 | 66 | 40 |
| [13/20,89/100] | vertical | 7/3 | 4 | 0 |

If E matches the new raw moment then \(\int_D QR(1_K-1_E)=0\). On all actual disagreement outside the null boundary Q has the correct sign and R>0. The integral is therefore nonnegative, strictly positive unless E=K a.e. Equivalently, adding a sufficiently large positive constant times the sum of the ten weak old step scores yields a finite old spline exact sign score on the four-strip support envelope: on any frozen wrong-sign site its sum has the correct sign with magnitude at least one, and elsewhere QR already has the correct sign. The global C² finite-spline obstruction at degree 16 is not contradicted: the step ridges are discontinuous. Not Lean-compiled.

**Dependencies:** [Forced-core proof](https://github.com/Sodelin/Research-Commons/blob/003ac637a7bd4c94470e44f09a5e603cfe6aabac/research/2026-12-10-proofbridge-forced-core-raw-twelve-and-fourteen/forced-core-twelfth-fourteenth-repair.md) for the explicit target, old menu, support, and exact multiplier kernel. The new discontinuous scores do not contradict the [global polynomial-only obstruction](https://github.com/Sodelin/Research-Commons/tree/978c488a3d5bfcb7fb9194fad81e6b68edf71de4/research/2026-12-10-proofbridge-quartic-higher-moments-and-obstruction). The replay independently implements the required exact recurrence; no solver installation or Lean formalization is needed for this replay.
