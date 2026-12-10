# Three extra pairs at the lattice midpoint: sharp full band

## Statement and scope

Normalize to an integer offset menu containing 0,1,2. All original offsets are assumed to lie on the lattice of the midpoint triple, so a single cycle can be normalized in this way. Let R=max |t−1| over the menu. A simple alternating bipartite cycle is required to have signed profile (m,−2m,m) on 0,1,2 and zero elsewhere. Write N for its number of selected rows (half its edge length), and k=N−2m for its number of canceling offset pairs. Assume R≥3.

1. For every k≥2, a single cycle satisfies m≤k(R−1)−1. This improves the inclusive upper bound at every k≥2.
2. If k=3, a single cycle satisfies m≤3R−5. Conversely, for all 2R−2≤m≤3R−5 the minimum is exactly N=2m+3, even if the menu has only one extreme offset. Thus 3R−5 is the sharp largest m with three extras for every such menu. No formula for all large k is claimed.

The lower bounds and construction below are hand proofs. The companion verifier independently checks the construction in a specified finite range, not the full lower-bound arguments.

## Defect and matching lemmas

Subtract 1 from the column coordinate, so an incidence of offset t jumps |t−1| layers. Label the k extra canceling offsets t_i and let r_i=|t_i−1|. Put W=max layer−min layer+1 over selected rows and shifted columns. Every layer holds at most one row and one column, hence W≥N. A connected cycle crosses every cut between successive layers in this hull positively and evenly. Writing x_c for the number of crossings, the total edge length over the layer coordinate is 2m+2Σr_i. Subtracting 2(N−1) gives
```
D := 2(Σr_i−m−k+1) = 2(W−N) + Σ_c (x_c−2).
```
The first term on the right counts missing row/column vertices in the hull. In particular D≥0, hence m≤k(R−1)+1.

Orient the positive matching P from row to shifted column, and the negative matching Q in the same direction (the alternating walk uses Q backwards). With vertices identified by layer, the row permutation of the actual oriented cycle is Q⁻¹P. The nonidentity arcs of Q have indegree and outdegree at most one, so they split into directed paths and cycles. Each path source lacks a column and each path sink lacks a row: otherwise that vertex would have no negative match. Every other missing vertex occurs in a wholly empty layer. Thus each path uses two holes. When all nonidentity shifts are ±R, a negative path is monotone, since reversing would return to the previous layer; a negative directed cycle is a reciprocal swap, by taking the largest layer in that cycle.

A cut already used twice by negative arcs and with total x_c=2 is blocked for P. Two consecutive blocked cuts isolate their intervening layer for P; this is impossible if the layer is occupied and all positive edges are nonzero. A cut used by a single negative arc and crossed only twice has exactly one positive crossing, directed parallel to the negative arc viewed from row to column. Indeed the actual traversal crosses equally often each way and reverses Q. Finally, if a cut has at most one positive crossing, no positive directed cycle can cross it.

In the layer graph of P, every Q-path source also starts a directed positive path, every Q-path sink ends a positive path, and all other positive components are directed cycles. When a single monotone negative path has exactly one positive crossing on each cut of its interval, no positive cycle can contain one of its internal junctions (the two adjacent cuts would prevent a nonzero outgoing plus from that vertex). They lie on the unique positive path, in the geometric order along the chain because every such cut only admits positive passage in the chain direction. Replacing the virtual identifications by the reversed negative chain then closes one cycle for each consecutive portion of the positive path. If there are r chain arcs, it gives r cycles before any other negative swaps. Replacing a negative reciprocal swap by two identity arcs, or restoring it, changes the row permutation by a left-composed transposition, which changes the number of cycles by one.

## The general equality gap

If m=k(R−1)+1, D≥0 forces every extra radius to equal R, both layer sets fill the hull, and all cuts have two crossings. The nonidentity negative arcs can only be swaps; an odd count is impossible and any swap blocks R consecutive positive cuts. Since R≥3, their interior contains a full occupied layer, in contradiction with the absence of positive zero edges (extra offsets are all extremal).

Now suppose m=k(R−1), k≥2. The sum of radii is at least kR−1. If the sum is kR−1 then D=0 so both layer sets fill the hull. Summing all shifts of the negative permutation must give zero, but there is exactly one exceptional radius R−1 and all other nonzero shifts are multiples of R. This is impossible modulo R. Thus all radii are R, and D=2.

If there is a negative path, it is the only one, with r≥1 arcs; there may be s reciprocal swaps, and k=r+2s. Its endpoints account for both holes, so there is no empty layer, and all cuts have two crossings. All R cuts of each swap block positives. These blocks are disjoint across swaps and disjoint from the chain's interval, because otherwise more than two negative arcs would cross some cut. The sR blocked cuts split the occupied hull into sR+1 parts, exactly one containing the positive path, so there are at least sR other positive cycles. The chain itself produces r cycles after reversal, by the preceding lemma. The swaps can merge at most s; hence at least r+s(R−1)≥2 cycles remain when k≥2 and R≥3.

If there is no negative path, then k=2s, with s≥1 swaps. If there are two holes, they form a single wholly empty layer, all cuts have exactly two crossings and the sR blocked cuts produce at least sR nonempty parts. If there are no holes, the sole cut with four crossings can cost at most one blocked cut: if just one swap crosses it, only that cut may fail to block; if two cross it, their four negative crossings block it, but the two swap intervals count it twice. All other swap cuts are distinct and blocked. Thus there are at least sR−1 blocked cuts and, with a full hull, at least sR nonempty parts. In either case the positive permutation has at least sR cycles, so after restoring s negative swaps at least s(R−1)≥2 remain. This proves the claimed general gap.

## The additional gap with k=3

The preceding bound leaves only m=3R−4 to exclude. The defect forces Σr_i∈{3R−2,3R−1,3R}. Each extra radius is nonzero in these cases because R≥3, so every positive edge is nonzero.

**Sum 3R−2.** D=0 makes the two layer sets full. The exceptional negative radii are either R,R,R−2 or R,R−1,R−1. In each case the largest radius R is strictly less than the sum of the other two. No choices of signs make the three shifts sum to zero, contrary to their being shifts of one permutation.

**Sum 3R−1.** The radii are R,R,R−1; their signed sum is nonzero modulo R, so the layer sets cannot be equal. D=2 forces one negative path, whose endpoints account for both holes, and every cut has two crossings. A reciprocal negative swap would block at least two adjacent cuts, stranding an occupied layer. Thus all three arcs are on one path. Any change of direction along this path makes its two consecutive arcs overlap on at least R−1≥2 consecutive cuts; these cuts are blocked, giving the same contradiction. So the chain is monotone, and the reversed chain closes all three positive path portions separately.

**Sum 3R.** All three radii equal R and D=4. Negative components are reciprocal swaps or monotone paths, so the odd number of negative arcs forces at least one path. If the hull has two holes, every layer is occupied and there is just one four-crossing cut. If there are four holes, all cuts have two crossings. There are three possibilities for the negative arcs.

* One swap and a singleton path. If all cuts have two crossings, the swap blocks R adjacent cuts, and at most one of the R−1≥2 interior layers can be wholly empty (the singleton path already accounts for two holes). If there is a four-crossing cut, at most one swap cut may admit any positives. For R≥4, the other swap cuts include a consecutive pair isolating an occupied layer. For R=3, the only possible nonblocked swap cut is its central cut. The singleton negative arc cannot cross an outer swap cut, which is already full, and its length three prevents it from crossing only the central cut without either outer cut. Thus both interior swap layers are full and have identity negative matches. The positive matching is trapped between the two blocked outer cuts, so it exchanges the two interior layers. This proper 2-cycle remains isolated in the actual row permutation.
* One path of length three. At most one four-crossing cut is available, and the adjacent cut sets of the two internal junctions are disjoint since their distance is R≥3. Thus at least one junction is on the unique positive path: placing a junction in a positive cycle would require a four-crossing cut adjacent to it. If both junctions lie on the path, their order agrees with the chain; a reverse passage between them would have to cross all R intervening cuts backwards, but all except perhaps one permit only positive passage in the chain direction. The reversal then closes three path portions separately. If only the first junction lies on the path, its initial portion closes when the negative chain is restored; if only the second lies there, its terminal portion closes. In either case a proper component closes.
* Two paths, of lengths two and one. Their four endpoints exhaust the holes and all cuts have two crossings. Write a→b→c for the two-arc negative chain, with its distinct intermediate layer b. Its adjacent cuts each admit at most one positive crossing, so b cannot lie on a positive cycle. Use a temporary negative matching replacing a→b→c by a→c and b→b (without changing the singleton chain). This is a matching between the same layer sets; reverting it transposes the rows a,b in the resulting row permutation. To yield one actual cycle, the temporary permutation must have exactly two cycles, and a and b must lie in different ones. Since both belong to positive paths, this requires that each positive path pair naturally with its own negative chain's source and sink (otherwise the two paths form one temporary cycle). It also requires b to lie on the other chain's positive path. But the natural positive path from a to c crosses both cuts adjacent to b, using up their only possible positive edges. The other positive path could not have a nonzero positive edge at b. This contradiction completes the exclusion.

## One-sided six-block construction on the whole band

Reflect as needed so t=R+1 is an allowed offset. Put A=m−(2R−3), so 1≤A≤R−2. A block (a,b,l) means one exceptional row-permutation transition of signed offsets (a,b), followed by |l| normal ±1 row transitions of sign l, using (2,1) for +1 or (0,1) for −1. In an exceptional transition the plus-offset a is at the current row, the minus-offset b is at the next row, and their difference a−b is the layer step. Starting at row 0, use:
```
(t,1,A), (t,1,R−2), (t,1,R−2),
(2,t,−(R−3)), (0,t,−(R−3)), (0,t,−(A+1)).
```
In spatial order the six intervals of reached rows are
```
[0,A+1], [R,R+A], [R+A+2,2R+A−1],
[2R+A,3R+A−2], [3R+A,4R+A−3], [4R+A−2,5R+A−4].
```
Each interval includes the first row after its exceptional transition, is traversed monotonically, and is nonempty even at R=3. They are disjoint, since A+1≤R−1 and the other bounds are visible in the table. The final block ends at row 0, so the row orbit closes once with no repetition. The three exceptional negative destinations, in order, are 4R+A−3, 2R+A−1, A+1. Their shifted columns replace y by y+R, giving 5R+A−3, 3R+A−1, R+A+1. These are respectively beyond the maximum row and in the two displayed gaps, so no changed column collides with an unchanged one. The transition equation ensures that positive columns are those same distinct columns in the prescribed order.

The normal positive-up count is A+2(R−2)=m−1, with one further plus offset 2 on the fourth exceptional transition. The normal positive-down count is 2(R−3)+A+1=m−2, with two further plus offset 0 on the last two exceptional transitions. Each sign uses t three times; every other negative offset is 1. Thus the cycle has N=2m+3. Since m≥2R−2, the general equality gap excludes k=2, and the elementary bound excludes k=0,1. This proves exact minimality throughout the band.

The optional code replay checks the literal row/column coordinates and signed histograms for both reflections, for every 3≤R≤100, 1≤A≤R−2. The algebraic interval proof, rather than that bounded replay, proves every integer R≥3.
