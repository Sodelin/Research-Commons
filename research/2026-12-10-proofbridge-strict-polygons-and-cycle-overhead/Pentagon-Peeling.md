# Strict pentagons also peel for the four rational Gardner rays

Short hand extension of the fixed four-view quadrilateral result. Let S={(1,0),(0,1),(2,1),(−1,2)} be the four **ray** directions, and take any compact class of strict convex pentagons in a fixed bounded region with a positive lower bound on all oriented cyclic vertex-triple determinants. Even if some projected vertices tie and the projected knots have no spacing, the shape is determined with a uniform Lipschitz inverse from raw projected moments of orders 0 through 7 in each of the four views. The comparison is also Lipschitz in full-profile L¹ discrepancy. This does not address arbitrarily degenerate pentagons.

We use the signed first-variation and peeling criterion proved in the companion strict-quadrilateral note. In each view a singleton constrains the projected velocity of that vertex. A tied pair gives a projected constraint on the other vertex when one of the pair is already fixed (via the affine density jump or the supporting-edge atom). Each vertex becomes fixed once it has two distinct direction constraints. Strictness excludes triples on one projected level. In the general N-gon proof the first variation measure is detected by raw moments of orders 0,…,2N−3 by the sign-polynomial and endpoint-atom argument, so orders 0,…,7 suffice here. What follows is the new all-pentagon peeling certificate for S.

## Every pentagon has a peeling seed

Label a vertex bad if it has fewer than two singleton views. It then has tie partners in at least three of the four directions. If all five vertices were bad, among the ten join edges of the pentagon at least eight are parallel to a ray of S. However each direction yields a matching on the vertices and thus can provide at most two edges, so there are exactly eight edges, with exactly two parallel disjoint edges per direction. The only possible degree pattern is (4,3,3,3,3), since each degree is at least three and the sum is 16. One vertex, relabel it 0, is never omitted by a direction's matching; the other four vertices are each omitted once.

Write 0,1,2,3,4 in cyclic order. For each omitted vertex, its ray matching on the remaining four vertices must be one of the two noncrossing matchings, since intersecting chords cannot be parallel. The choices are:
- omit 1: (02,34) or (04,23);
- omit 2: (01,34) or (04,13);
- omit 3: (01,24) or (04,12);
- omit 4: (01,23) or (03,12).

Each edge can occur only in one ray. In the choices omitting 2 and 3, exactly one selects 01 and the other 04. If omit 2 selects 01 and omit 3 selects 04, then omit 1 would repeat 34 or 04, impossible. Hence omit 2 selects (04,13) and omit 3 selects (01,24). This forces omit 1 to select (02,34) and omit 4 to select (03,12). So the unique combinatorial pattern is
02 ∥ 34, 04 ∥ 13, 01 ∥ 24, 03 ∥ 12.

Apply an affine change putting p₀=(0,0), p₁=(1,0), p₄=(0,1), preserving orientation because these neighbors span the interior wedge in cyclic order. The middle relations imply p₂=(u,1) and p₃=(1,v). The two other relations give u(v−1)=1 and v(u−1)=1, whence u=v and u²−u−1=0. The edge p₄p₀ is a supporting line and strictness forces u>0, so u=v=φ=(1+√5)/2. The four directions in these coordinates are the slopes 0,∞,1/φ,φ. Their cross ratio in this ordering is φ⁻², irrational; every reordered cross ratio is also irrational, being obtained by an invertible fractional linear transformation with rational coefficients. The original menu S has four rational ray slopes, and thus a rational cross ratio in any ordering. Since affine changes preserve projective cross ratio, the all-bad case is impossible. Therefore at least one vertex has two singleton views and is fixed by peeling.

## Every remaining vertex peels

In any stable unresolved set after peeling, each vertex is still tied to a different unresolved partner in at least three of the four directions; otherwise two singleton-or-fixed-partner views would fix that vertex. With at least one seed there are at most four unresolved vertices. If any remain there must be exactly four, and every join edge among those four must be parallel to a ray of S. As in the quadrilateral note, that would force a parallelogram with its harmonic side-and-diagonal direction set, impossible for S (its cross ratio in slope order 0,∞,1/2,−2 is −1/4 and its orbit contains none of −1,1/2,2). Therefore all five vertices peel.

Injective moment derivative now follows at every strict pentagon. On the chosen compact vertex domain this gives a uniform positive minimum singular value and local Lipschitz by Taylor expansion. Global Lipschitz follows by compactness and shape injectivity: moments through 2N−3=7 force equality of each piecewise-affine projected profile by the sign-polynomial argument in the companion four-view packet, and the four rays of S determine every convex body exactly. The exact ray choice and its continuous uniqueness are recorded by [Gardner, update p. 6](https://faculty.gardner.wwu.edu/Update%20Version%203_0.pdf#page=6), citing [Gardner–Gritzmann, Theorem 6.2(i)](https://doi.org/10.1090/S0002-9947-97-01741-8). No Lean proof or external priority claim.

