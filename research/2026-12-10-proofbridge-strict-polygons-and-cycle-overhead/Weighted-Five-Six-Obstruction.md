# No positive weighted 5:6 center switch in four distinct directions

Nolan Downard and Dot, December 10, 2026. This is a finite-support result related to [Gardner Problem 2.8](https://faculty.gardner.wwu.edu/Update%20Version%203_0.pdf#page=6). Let \(F,G\) be disjoint sets of respectively five and six distinct plane centers. It is impossible to assign all eleven centers strictly positive masses so that the two signs have equal projected measures in four distinct parallel views. This applies to every such menu and needs no convex-separation assumption. It does not exclude \(6{:}6\), \(5{:}7\), or larger weighted supports, and makes no claim about arbitrary measurable competitors.

## Hand pruning and a canonical injective view

For a fixed view, group centers by their projected scalar coordinate. Every group, called a block, must have at least one center of each sign, by positivity and projected equality. A pair of distinct centers can be in the same block in at most one of the four views. Any F center therefore needs at least one G partner from each view, all distinct, so its G block size in any one view is at most \(6-3=3\). For any G center, the same argument bounds the F block size by \(5-3=2\).

To bound the total numbers of same-sign pairs sharing a block, consider either sign alone. Let \(C\) be the adjacency matrix of the graph connecting a pair of its centers if they **never** share a block; let \(w>0\) be its weight vector. For a center of this sign, summing the four equal block masses gives four times its own mass plus the masses of its same-sign cofiber neighbors, equal to the sum of the masses of all its opposite-sign cofiber neighbors. The pairs cannot repeat so they are counted only once. Subtract the common mass total and rewrite to obtain \(Cw=3w+u\), with \(u_i\) the total mass of the opposite centers that never share a block with center \(i\).

Every component has at least four vertices, by choosing a maximum-weight vertex in the component and applying \(Cw\ge3w\). With five or six vertices the graph is therefore connected. Its top eigenvalue is at least three by the Rayleigh quotient. Write \(n,e,d(j)\) for its vertex count, edge count and degrees. The row-sum bound on \(C^2\) gives
\[
\lambda(C)^2\le\max_i\sum_{j\in N(i)}d(j)\le 2e-n+1.
\]
The second inequality subtracts \(d(i)\) for \(i\) and at least one for all other nonneighbors from the total degree. In a connected graph equality at the upper bound is possible only for a star or complete graph: positivity of the Perron eigenvector implies that every row sum of \(C^2\) must equal the bound. Hence for each vertex every other nonneighbor has degree one. Every nonleaf is then universal, and two universal vertices would make every vertex a nonleaf. This excludes equality when \(n=6,e=7\). Thus \(e\ge7\) at five centers and \(e\ge8\) at six. Taking complements, the total numbers of cofiber pairs within F and within G across all four views are at most **three and seven**, respectively.

Since F has at most three such pairs across four views, at least one view is injective on F. It has exactly five blocks, with one containing two G centers and each of the other four containing one G center. Order that view first and relabel both signs to fix this partition.

## Exact finite weight filter

The [standalone integer replay](weighted56-check.cpp) builds every permitted later-view block structure from a partition of F into parts of size at most two and a partition of G into parts of size at most three, with the same number of parts and a bijection between them. Including only views that have no repeated cofiber pair with the canonical first view leaves 3,180 possible later views. The remaining three views may be unordered: the necessary block-balance equations and all pair-count filters are invariant under permutation of those views.

Reject a repeated pair of any type (F–F, G–G, or F–G) across views, or a cumulative within-sign pair count exceeding three or seven. In the intermediate pair filter, reserve one G pair for the final view: that view has at most five blocks, so six G centers force a pair. There are 209,340 compatible intermediate pairs and 327,768 surviving four-view block systems. These are necessary combinatorial possibilities, so including patterns that are not realizable in geometry cannot invalidate the exclusion.

Each block yields one homogeneous linear equation in the eleven masses. In 321,320 cases the matrix has full column rank modulo the prime 1009, certifying full rank over the rationals and reals. Each remaining 6,448 systems has exact rational nullity one. The replay performs integral row reductions with exact gcd normalization, constructs and verifies a nonzero integer generator of the kernel, and checks that neither its signs nor their reversal is strictly positive in all eleven coordinates. A one-dimensional real kernel with such a generator has no positive vector. Thus no surviving block model admits positive masses; there is no need to test realization of the projected lines.

Replay with an existing GNU C++17 compiler supporting signed 128-bit intermediates:
~~~
g++ -O3 -std=c++17 weighted56-check.cpp -o weighted56-check
./weighted56-check
~~~
The counting and weight checks are exact finite computation, not Lean or a numerical LP. The geometry-to-block pruning is by hand.
