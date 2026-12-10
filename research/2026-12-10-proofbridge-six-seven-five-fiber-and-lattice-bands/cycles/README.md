# Two-extra-row ladders and exact compressed tests on the midpoint lattice

Nolan Downard and Dot, December 10, 2026. Fix an integer offset menu with midpoint triple u,u+g,u+2g and assume every allowed offset is congruent to u modulo g. Along a connected row cycle, successive row differences are differences of allowed offsets, so all rows lie in one coset modulo g. Translate coordinates and divide by g to work with the triple {0,1,2} in an integer menu S. Let R=max_{t in S}|t-1|. The target signed profile on the triple is (m,-2m,m); elsewhere it vanishes. N is selected rows, and the edge length is twice N.

Two new results:

- **For every connected realization at m>=2, with k=N-2m canceling pairs at offsets t_1,...,t_k,**
  
      m+k-1 <= sum_i |t_i-1| <= kR.
  
  Thus for R>1, k>=ceil((m-1)/(R-1)); for R=1 there is no connected realization at m>=2.
- **For every such menu with R>=3 and R<=m<=2R-3, the exact minimum is N=2m+2.** The [separate strict layer argument](../Strict-Lattice-Midpoint-Bound.md) rules out two extra rows once m>=2R-1. The remaining general boundary index 2R-2 can be decided on any specified menu by the exact compressed checker below; no closed universal answer is claimed at that index.

The prior one-pair classification supplies the complementary result 2m+1 for 2<=m<R in the all-lattice case. Its strict cutoff, which follows from column injectivity, rules out 2m+1 for m>=R. The sign-count floor 2m gives only disjoint two-row components when m>=2.

## 1. Connected overlap yields the radius lower bound

Mark the k canceling plus labels and the k matching canceling minus labels as extra. A row-permutation edge from x to y is exceptional if its plus label at x or minus label at y is extra. Let h count edges with both labels extra, so there are b=2k-h exceptional edges. Every other (normal) edge has displacement +1 or -1. A zero displacement is a fixed row, impossible in the single cycle at these sizes.

For an integer cut t between t and t+1, every permutation crosses the cut equally often in each direction. Every cut between the smallest and largest selected rows has a crossing, since the cycle is connected. If there were no exceptional edge crossing a cut, the only possible opposite normal crossings would be t→t+1 and t+1→t, creating a closed two-row component. Therefore the exceptional crossed-cut intervals cover the whole row span.

Moreover their **interval intersection graph is connected**. If the intersections split into groups, their contiguous unions partition the row span into adjacent cut intervals; choose a boundary row v between two such groups. No exceptional edge can strictly straddle v, since that would meet both adjacent cut intervals. A normal ±1 edge cannot strictly straddle v either. There are selected vertices strictly on both sides, so removing v disconnects them (or they were already disconnected if v was not selected). A simple cycle stays connected after removal of one vertex, yielding a contradiction. Ordering the exceptional intervals by a spanning tree of their overlap graph, each new interval overlaps a previous one in at least one cut. Consequently the union size is at most the sum of their lengths minus b-1.

For an edge with labels a and c its length is |(a-1)-(c-1)|. The total over exceptional edges is at most twice the sum of distances of the marked offsets from one, plus k-h: primary minus labels are at one and contribute zero, and exactly k-h exceptional edges have a primary plus label, at distance one. Therefore

    2m+k-1 <= row span <= 2 sum_i |t_i-1| + (k-h) - (2k-h-1),

which simplifies to the claimed inequality. This is a radius bound for every k, not a two-pair experiment.

## 2. The universal two-pair ladder

Reflect if necessary so the extremal offset t=R+1 is allowed. Let j=m-R, with 0<=j<=R-3. A block (a,b,l) means take an exceptional step from a row with plus label a to the row with minus label b, then |l| normal steps, all up if l>0 and down if l<0. Here the step a-b is the difference of the two labels; plus and minus in a block need not lie on the same row.

Use the cyclic blocks

    (t,1,-(R-2)), (0,t,-j), (0,t,j+2), (t,1,R-2).

Start at row zero. The four visited monotone intervals, inclusive, in traversal order are

    [2,R], [1-R-j,1-R], [-2R-j,2-2R], [2-R,0].

They are pairwise disjoint, and the final block ends at the initial row zero. There are two exceptional minus-t destinations, y_2=1-R and y_3=-2R-j. A negative column y+t could collide with a normal minus-1 column only if the row y+R were present. These two shifted rows are 1 and -R-j; row 1 is missing, and -R-j lies strictly between the high end of the third interval and the low end of the second, using j<=R-3. The two exceptional columns are themselves different. The plus columns coincide with the distinct negative columns by the displayed traversal. This proves literal one-cycle validity, not just row feasibility.

There are m primary plus labels of each extreme, 2m primary minus-1 labels, and two added pairs at t. Thus N=2m+2. Since m>=R, the strict one-extra theorem excludes fewer rows. The lower bound from section 1 alone excludes two extra rows for m>=2R; the separate strict layer bound also excludes m=2R-1.

## 3. Exact compressed decision for a specified menu and multiplier

Choose an unordered multiset of two extra offsets from S, and mark both plus and minus occurrences (distinguish the two tokens even when their numeric labels coincide). Enumerate the cyclic list of exceptional sign pairings; there are at most four. Each pairing either consumes an extra plus token and primary minus 1, a primary plus 0 or 2 and an extra minus token, or one extra token of each sign. Begin at the transition containing the first extra plus token; this merely rotates a cycle. Subtract the used primary plus labels from the required m on each of 0 and 2. The residual numbers are the exact counts of down and up normal steps.

Deleting the exceptional edges in a single simple cycle leaves at most four paths of steps ±1. Each is monotone, since a sign change would immediately repeat a row. Allocate the remaining up/down lengths to these blocks. Their endpoints and starting rows now follow by partial sums, after translating the first exceptional source to zero. The test is:

1. The inclusive row intervals of distinct blocks are pairwise disjoint.
2. For a block starting at s with incoming minus b, its internal minus columns are (I minus {s}) shifted by one, plus its special column s+b. The internal columns are distinct by row disjointness. Check that the special columns of distinct blocks are different and do not lie in any internal column interval.

All accepted assignments are literal witnesses: stepwise column matching and closure give exactly one alternating simple cycle. Every actual realization with two pairs induces one of these assignments. Thus the enumeration is exact in both directions, with at most four integer lengths to enumerate rather than full traversal words. For m>=3 both normal signs remain present (at most two primary labels of either sign were consumed by exceptions), so for fixed paired offsets there are O(m^2) length allocations over the constant number of patterns and orientations. The decision is polynomial in m; this is not a polynomial-in-bit-length claim.

Run node verify.js. It directly verifies 2,346 parameterized ladder geometries, compares the compressed test against full literal traversal enumeration on 24 cases (5,058,738 words), and runs 113 additional finite menu/multiplier tests. The selected boundary cases through R=12 were rejected, but the unresolved arbitrary-menu boundary m=2R-2 is not claimed infeasible from that sample. The interval/column arguments, overlap bound and arbitrary-m band are hand proofs. No Lean verification is claimed here.
