# Gardner's four-view menu needs at least seven equal-mass centers per sign

Nolan Downard and Dot, December 10, 2026. This extends the [earlier five-center menu obstruction](https://github.com/Sodelin/Research-Commons/blob/02b47441273009eb0be48c6b28a7cdf4b7f85097/research/2026-12-10-proofbridge-fixed-views-and-fifteenth-ray/Weighted-Five-Center-Menus.md) for one concrete menu: the [Gardner Problem 2.8 example](https://faculty.gardner.wwu.edu/Update%20Version%203_0.pdf#page=6). There is no convex-separated switch of at most six distinct **equal-mass** centers on each sign for this menu. The [previously published eight-center disk switch](https://github.com/Sodelin/Research-Commons/blob/f91f6c3dfe7645ea47b6c140cc7f88385e1ccefc/research/2026-12-10-proofbridge-two-view-bounds/README.md) therefore sits one above the new lower bound. Seven centers, unequal weights at size six, and other four-view menus are not resolved here.

The normal coordinate maps in Gardner's example are \(x,y,-x+2y,2x+y\). Put \(X=x-2y\), \(Y=-x\); these are proportional to \(Y,X+Y,X,X+5Y\), respectively. Hence the menu is equivalent to the normal forms \(X,Y,X+Y,X+5Y\), and invertible linear changes preserve matching of projected center multisets and convex-hull membership. The classification at cap five already excludes this menu since its normalized \(t=5\) is neither harmonic nor golden. To document that the classical menu distinguishes convex bodies, use [Gardner–Gritzmann, Proposition 6.1 and Theorem 4.5](https://doi.org/10.1090/S0002-9947-97-01741-8), or Gardner's explicit attribution in the cited Problem 2.8 update: the rational ordered cross ratio of \(0,1,5,\infty\) is \(5/4\), outside the listed bad values.

## Finite matching and linear reduction

Write \(F,G\) for the two size-six center sets. For each view, match equal projected coordinates by a permutation of G labels. The four permutations are pairwise distinct in every row because two different normal forms uniquely determine a point, and F and G are disjoint. Normalize the first permutation to the identity by relabeling G. Simultaneous relabeling of F and G now conjugates all permutations, so normalize the second permutation by cycle type. Its only possible types are \(6\), \(4+2\), \(3+3\), and \(2+2+2\). Enumerate the remaining two permutations with the disjointness test, giving 6,034 systems.

As in the cap-five proof, the first two maps determine each G coordinate separately from F; translate \(F_0\) to zero. The last two maps yield ten linear equations in the ten other F coordinates, with one redundant equation omitted per map because summing all equations gives zero. The [standalone integer and rational replay](t5-six-center-check.py) uses exact row operations and yields:
- 2,780 systems with zero kernel;
- 714 one-dimensional kernels forcing a repeated point;
- 2,128 other one-dimensional kernels with a G point in \(\operatorname{conv}(F)\);
- 390 two-dimensional kernels, checked on 20,368 real projective intervals;
- 22 three-dimensional kernels, all forced into the double-hexagon structure proved impossible below.

The first and second categories cannot be switches. The third uses planar convex-hull membership by points, segments, and triangles.

## Checking the entire two-dimensional kernels

Write a kernel element up to common nonzero scaling as \(z_0+s z_1\), except for the one projective parameter at infinity. Each point is affine in \(s\); signed triangle oriented areas are degree at most two. Compute the union of all real roots of the nonzero area polynomials for triples of centers by exact quadratic arithmetic. The replay encloses distinct irrational roots by disjoint rational intervals, with square root bounds from integer square root. For each open cell between consecutive roots (and the two unbounded cells), choose one rational parameter and exhibit a G vertex in a nondegenerate F triangle by exact signs. Those signs persist throughout its cell. Every one of the 20,368 cells has such an obstruction.

Being a valid convex-separated switch is open in these point coordinates: distinct centers and positive distances from the closed convex hull are strict. So an isolated root or the projective parameter at infinity cannot hide a valid switch when no open cell works. This is a complete interval check, not sampling a dense finite grid and presuming continuity of the answer.

## Why the double-hexagon structure cannot work

For each of the 22 three-dimensional kernels, removing one of the four view matchings gives two disconnected three-versus-three components. The three remaining matchings pair all opposing points in each component. The replay checks throughout the kernel, by linear identities on a basis, that every matching edge of the fourth view from the first component has one common displacement \(v\), and every matching edge out of the second has displacement \(-v\). Each of these edges crosses components. So the configuration is exactly
\[
F=A\cup(B+v),\qquad G=B\cup(A+v)
\]
for the two color classes \(A,B\) of one three-view component. The case \(v=0\) repeats centers. Otherwise, the convex hull of \(A\cup B\) is a hexagon with the two colors alternating around it: each of the three measured line directions has two supporting lines, each containing at least one center of each color by profile balance, hence two hull edges. Six edges exhaust the six centers, and all edges have opposite-color endpoints. This is the elementary supporting-line argument of [Alpers–Larman](https://arxiv.org/pdf/1406.0781), before any lattice hypothesis.

For a vertex of this hexagon, a covector whose value strictly exceeds those of the two neighbors is in the interior of its normal cone (it strictly exposes the vertex). The six normal cone interiors are disjoint cyclic intervals in the same alternating color order. Suppose every center of \(G\) lay outside \(\operatorname{conv}(F)\). For each \(a+v\) with \(a\in A\), choose a covector strictly separating it from \(\operatorname{conv}(F)\). Its value at \(v\) is positive (compare with \(a\)), and its value at \(a\) exceeds every value on \(B\) (compare with \(B+v\)). Thus all three A normal cone interiors meet the positive semicircle of covectors on \(v\). For each \(b\in B\), the reverse separation gives a covector negative on \(v\) in the interior of the B normal cone. But the positive semicircle is a connected arc: meeting two or more distinct A cone interiors forces it to contain an intervening B cone interior in full. That B cone cannot meet the negative semicircle. Contradiction.

This argument in fact excludes convex-separated switches of any nondegenerate convex polygon with alternating vertices whenever the two components have this translated-swap structure. The exact replay only uses it on the 22 six-center kernels here. All statements concern finite signed center models with equal masses, not unrestricted measurable rivals.

[ProjectionGeometry.lean](ProjectionGeometry.lean) checks the integer normalization identities, triangle area splitting, and the linear interval containment step underlying the semicircle argument. It does not formalize real projective root isolation, the normal-cone geometry, or the full 6,034-case census.
