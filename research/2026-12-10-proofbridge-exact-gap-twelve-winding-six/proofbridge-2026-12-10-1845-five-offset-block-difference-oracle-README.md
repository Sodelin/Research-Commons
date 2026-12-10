# Exact symbolic gap oracle by ordered ordinary blocks

Let a≥2 be integral, D=a+1, T=a+2, and S_a={0,1,a,D,T}. A simple alternating bipartite cycle uses distinct integer row vertices and distinct integer column vertices (with opposite colors distinguished even when their integer coordinates agree). Its positive arcs are R(x)→C(x+t), and its negative arcs are C(y)→R(y−t), for t∈S_a.

Fix a winding m≥1 and an arbitrary exact cancellation histogram (c_0,c_1,c_a,c_D,c_T) of nonnegative integers, with k their sum. The desired signed profile is (am,−Dm,0,m,0). There is a finite, explicit union of integer intervals that is exactly the set of parameters a where this histogram is feasible. It can be computed using only the exceptional-arrow word and one physical order of its blocks. There is no graph or search width growing with a. Every chart has at most h=m+2k−c_0−c_1 variables and 2h−1 difference inequalities, and its exact interval endpoints can be computed in O(h^4) elementary integer operations by the polynomial min-plus calculation below. The number of charts is still potentially factorial; no efficient search across all charts, or numerical κ_6, is asserted.

## 1. Integer interleaving makes each ordinary block an interval

In place of integer coordinate x with a separate color bit, encode R(x) as z=2x and C(x) as z=2x−1. This is a bijection from all bipartite vertices onto the integers. Both +0 and −1 now move from z to z−1, and exactly those two arrow types do so. An exceptional +t arc changes z by 2t−1, and an exceptional −t changes it by 1−2t. Thus the increment of exceptional arrow i is an affine function δ_i(a) with even slope. Its source parity is ρ_i=0 for + and ρ_i=1 for −; its target parity is the opposite.

Delete the h exceptional arrows from a directed cyclic order, and index block i as the path after exceptional arrow i−1 and before exceptional arrow i, cyclically. Each block consists of a full consecutive descending integer path

    H_i, H_i−1, ..., L_i,       H_i≥L_i.

A block may be just one vertex (H_i=L_i), which is what happens for two consecutive exceptional arrows. Every cycle vertex belongs to exactly one block: an exceptional arrow joins the last vertex of one to the first vertex of the next, and neither endpoint is omitted. Its equality is

    H_i = L_{i−1} + δ_{i−1}(a).

Because the z-encoding is injective on the union of both colors, simplicity is **exactly** disjointness of the integer intervals [L_i,H_i]. For a permutation π giving their order from lower to higher z, this is equivalent to the h−1 adjacent inequalities

    H_{π(j)} + 1 ≤ L_{π(j+1)}.

This includes the endpoint cases without extra branches. In ordinary physical coordinates a tie is possible when the lower block has top column C(x)=2x−1 and the higher block has bottom row R(x)=2x. This is consecutive z, not repeated z. Such a tie can include singleton blocks. Two vertices of the same color at x would be equal z and are rejected. Opposite-color equal-coordinate vertices in the other order cannot be an increasing z adjacency. Three blocks cannot tie at x because there are only two z vertices at x. No separate row-order or column-order choices are needed.

## 2. Difference constraints, and both directions

Write L_i=2ℓ_i+ρ_i, with ℓ_i integral. For a fixed cyclic word and permutation π the two types of constraints become, with indices cyclic,

    ℓ_i−ℓ_{i−1} ≤ floor((δ_{i−1}(a)+ρ_{i−1}−ρ_i)/2),
    ℓ_{i−1}−ℓ_j ≤ floor((ρ_j−ρ_{i−1}−δ_{i−1}(a)−1)/2)
                    for each consecutive pair i,j in π.

They are precisely integer difference constraints. The floors do not create parameter residue classes because the slopes of δ_i are even. Both right sides have the form u a+v with u∈{−1,0,1} and |v|≤2. The latter follows directly from t∈{0,1,a,a+1,a+2}: in the first inequality a positive arrow contributes t−1, and a negative arrow contributes 1−t−ρ_i; in the second a positive arrow contributes −t, and a negative arrow contributes t−2+ρ_j. Remove the ±a part before taking the bounded constant v; the only small exceptional labels are +1 and −0.

Necessity: start from a simple cycle, retain its cyclic exceptional labels, take its actual L,H and order the disjoint integer blocks. The constraints follow immediately from the ordinary decrements, exceptional increments, and no common vertices. Every chart encountered this way is one that the oracle enumerates.

Sufficiency: from any solution, define the parity-correct L_i and H_i by the displayed equality; form the descending integer paths and join them in the given cyclic order by the exceptional arrows. Each exceptional jump is exactly the prescribed signed offset: L_{i−1} has the source parity and its translated H_i has the opposite parity. The ordinary arrow at each step is exactly +0 if its source is even and −1 if odd. Disjoint intervals give a single directed simple cycle, not a disconnected union, since all blocks are traversed in one specified cyclic order. This also covers h=1: there are no interval-order inequalities, and its unique block is closed by the stated single exceptional jump.

For a general exceptional histogram not assumed to be on the desired ray, require at least four total arrows to exclude the two-edge double traversal of a single bipartite edge. The count of unit downward arrows is exactly Σ_i δ_i(a) by telescoping, hence the additional check is h+Σ_i δ_i(a)≥4, which is another affine parameter inequality and does not introduce a variable. If h=0 no cycle is possible because every arrow would strictly decrease z. For the winding ray the inequality is automatic, as verified next.

## 3. Exact cancellation check for the prescribed ray

Construct the exceptional multiset using c_0 negatives at 0, c_1 positives at 1, c_a and c_T of each sign at a and T respectively, m+c_D positives and c_D negatives at D. Its size is h=m+2k−c_0−c_1≥1. Enumerate its cyclic orderings (enumerating all linear words with repetitions is also sound) and all physical permutations π. No ordinary counts need to be supplied to the chart. In a resulting closed cycle, first-moment balance in the original x-coordinate forces the number of negative 1 arcs to be the sum of signed exceptional offsets, Dm+c_1. Equality of the numbers of positive and negative arcs then forces the number of positive 0 arcs to be am+c_0. Thus the reconstructed cycle has exactly the desired histogram and N=Dm+k rows. In particular h+Σδ_i(a)=2N≥6. Conversely every desired cycle has exactly this exceptional multiset.

## 4. Endpoints and reconstruction

Put an arc i→j of weight u a+v in the difference graph for each ℓ_j−ℓ_i≤u a+v. A solution is equivalent to absence of a negative directed cycle. One direction sums constraints; for the converse add a zero-weight source pointing to every vertex and use shortest-path distances. With no negative cycle, cycles may be removed from walks without increasing weight, so minimum distances exist and are integer. The edge inequalities hold by extending a shortest path.

For every directed cycle, write its weight as U a+V. If U>0 it imposes a≥ceil(−V/U); if U<0 it imposes a≤floor(V/(−U)); if U=0 it rules out the chart precisely when V<0. Maximize all lower bounds with a≥2 and minimize all upper bounds with +∞, also imposing the at-least-four check when needed. This is exactly one possibly empty integer interval, including both finite endpoints. Union over the finitely many charts gives the asserted parameter set. Integer shortest distances at any accepted parameter give the explicit cycle by the construction above.

A polynomial alternative to enumerating directed cycles: for each start vertex and length d=0,...,h, keep the minimum intercept of walks to each vertex with fixed slope U; nonattainment is +∞. Initialize a zero empty walk and update each traversed edge by adding its slope and intercept. For each U take the least intercept among closed walks from all starts, lengths 1,...,h. Every simple directed cycle has length at most h, including self-loops, and every closed walk decomposes into cycles. Hence checking this table is exactly equivalent to no negative directed cycle. All slopes lie in [−h,h]; there are O(h) edges, O(h) starts, and O(h) lengths, giving O(h^4) operations and O(h^2) working memory. This calculation is exact even if the graph has parallel arcs or is disconnected.

As a useful output-size consequence, every unbounded chart admits a single affine interval map for all sufficiently large a. For each vertex choose a path from the zero source whose pair (slope,intercept) is lexicographically least among simple paths. An original simple path has at most h−1 difference-graph edges, each with intercept magnitude ≤2. Above a=4(h−1), a unit reduction in slope outweighs any possible intercept difference, so the chosen affine weight equals its shortest distance at every accepted parameter in that tail. The resulting L_i and H_i are affine and specify the whole cycle in O(h) interval endpoints, even though it may have arbitrarily many ordinary vertices. This is a witness-description statement, not a faster bound on the first gap of attainment.

## 5. Replay and exact limits

The companion standard-library Node source implements chart construction, polynomial endpoints, integer point reconstruction and literal checking of the signed cycle. It compares the endpoints to an independent simple-cycle enumeration, checks empty and both finite/unbounded chart domains, and checks shared physical-coordinate row/column endpoints. It also extracts charts from known explicit cycles of the companion two-winding-return packet a=5,...,28 and m=1,...,4, and checks the signed profile at the chart's lower endpoint, originating gap, and upper endpoint or a later gap. Run `node block-difference-oracle.js`. The frozen replay exited zero in 2.862 seconds, checking 23,169 charts and 1,283 complete witnesses. In its generic test cases it saw 22,975 empty, 94 unbounded and four finite charts, and 90 shared physical-coordinate endpoint ties. The generic exceptional word (+T,−a,+1,−0,+T,−D,−a) with physical block order (0,2,3,4,6,1,5), indexed from zero, has exact chart domain {3,4}; this example is not a claim about the prescribed winding ray. The mathematical claim is the hand equivalence above, supported by bounded integer replay; it is not a full Lean formalization and it does not determine κ_6. A separate exploratory κ_6 row-frontier register exceeded its prescribed memo cap on some branches; that is not evidence of infeasibility.
