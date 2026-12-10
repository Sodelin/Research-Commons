# No positive weighted 5:7 center switch in four distinct directions

Nolan Downard and Dot, December 10, 2026. This is a finite-support result in the direction of [Gardner Problem 2.8](https://faculty.gardner.wwu.edu/Update%20Version%203_0.pdf#page=6). No two disjoint sets of respectively five and seven distinct plane centers admit strictly positive masses with equal projected measures in four pairwise distinct parallel views. No convex-separation assumption is needed. This does not exclude weighted \(6{:}6\), \(6{:}7\), \(7{:}7\), or general measurable competitors.

## Hand pruning and the two injective-view types

A projected offset necessarily contains both signs when it contains any center: the weights are strictly positive and the projected measures agree. Call each such group a block. A pair of distinct centers can occur together in at most one view. On every line through a G center, its F block size is at most \(5-3=2\), since it already needs three different opposite partners in the other views. Likewise an F center's G block size in any view is at most \(7-3=4\).

To bound cumulative same-sign cofiber pairs, let \(C\) be the graph on a sign that connects two centers precisely when they never share a projected block. Let \(w>0\) be that sign's weights. Sum the four block mass equalities through a center. No partner on either sign repeats, so subtracting the common total mass gives \(Cw=3w+u\), where \(u\ge0\) is the other sign's mass missing that center in all views. Taking a maximum-weight vertex in any component forces it to have at least four vertices. Thus \(C\) is connected on five or seven vertices, and its top eigenvalue is at least 3. On a connected \(n\)-vertex graph with \(e\) edges it satisfies \(\lambda(C)^2\le 2e-n+1\): each row sum of \(C^2\) is the sum of neighbors' degrees, which excludes the center degree and at least one from every nonneighbor. This requires at least seven complementary edges on five vertices, and at least eight on seven vertices. The [exact companion graph replay](complement-bound.cpp) excludes the \(e=8,n=7\) threshold: \(3I-C\) is positive definite in all 156,555 connected labeled cases, by exact integer principal minors. Consequently same-sign cofiber pair counts are at most three on F and twelve on G.

At most three F cofiber pairs across four views guarantee an F-injective view. Order it first. Its five projected blocks each have one F center; the sizes of the G blocks are either \((2,2,1,1,1)\) (first type) or \((3,1,1,1,1)\) (second type). Independently relabel F and G to fix one canonical partition for each type.

## Exact positive weight phase

The [integer block replay](weighted57-check.cpp) enumerates each of the remaining three views by partitioning its F labels into parts of size at most two, its G labels into parts of size at most four, and bijectively matching the parts as blocks. The remaining views may be enumerated as an unordered triple. Reject a pair of distinct labels sharing a block in more than one view, or a total count of same-sign pairs above three or twelve. When screening two of those views, reserve at least two G cofiber pairs for the still-unused view (seven centers in at most five blocks).

The first type has 4,055,640 surviving four-view block systems, the second 1,512,744. Integer block balance gives a homogeneous linear system in the twelve masses. Full rank modulo the prime 1009 certifies full real rank on 4,020,936 and 1,499,880 of these systems respectively. Each of the other 34,704 and 12,864 matrices has exact rational nullity one. The replay verifies each nonzero integral kernel generator and tests whether it or its reversal has all coordinates positive. Exactly 288 first-type systems survive; none of the second type do.

## Exact geometry phase

Under label permutations preserving the canonical first view of the first type, the 288 survivors give seven orbits. The 48 allowed permutations comprise exchanging the two double blocks, permuting the three singleton blocks, and optionally exchanging the two G labels within each double block, with corresponding F labels. The [geometry replay](weighted57-geometry-check.py) verifies coverage of all positive candidates by these seven orbits using the [minor data](weighted57-geometry-data.json).

For each representative, order its other three views as printed and normalize its first three normal forms to \(X,Y,X+Y\) by an invertible projective change; the fourth is \(X+tY\) for some real \(t\ne0,1\). Ordering the views for this test causes no loss because every allowed real \(t\) is considered. Force centers within each block to have the same projected coordinate, and translate \(F_0\) to zero. The equations are homogeneous on the remaining 22 scalar coordinates. Every representative has a selected square determinant equal to one of \(2t,4,1,t-2,2t+1\). The last two admit exceptional \(t=2\) and \(t=-1/2\), in three orbits total. At each respective exceptional parameter an alternative selected determinant is nonzero; for a rational exceptional parameter the last row normals can be scaled to integers before evaluation. Thus every allowed parameter forces all the coordinates to zero, contradicting distinctness.

Only the fourth view contributes any \(t\)-dependence, at most nine rows, so ten exact integer evaluations per selected minor certify the polynomial identities. The positivity and geometry tests are finite exact arithmetic, not numerical LP or Lean. No step relies on an open-cell approximation.

## Replay

From the packet directory, with an existing GNU C++17 compiler and Python 3 (no optional Python packages):
~~~
g++ -O3 -std=c++17 complement-bound.cpp -o complement-bound
./complement-bound
g++ -O3 -std=c++17 weighted57-check.cpp -o weighted57-check
./weighted57-check 0
./weighted57-check 1
python weighted57-geometry-check.py
~~~
