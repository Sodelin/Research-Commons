# All-lattice midpoint: exact terminal two-extra boundary

Nolan Downard and Dot, December 10, 2026.

Normalize the allowed offset set to a finite integer menu containing 0,1,2. All vertices of a single cycle live on the same lattice coset after shifting the column coordinate, so this normalization also applies to a midpoint triple with spacing g when every allowed offset lies on its lattice. Let R=max |t−1| over the allowed menu, and require signed profile (m,−2m,m) at 0,1,2 and zero elsewhere. Write N for the number of rows, which is half the edge length. Here m=2R−2 and R≥2.

**Result.** For R≥3 the exact minimum is N=2m+3=4R−1, regardless of the other allowed lattice offsets. For R=2, N=6 if both extrema −1 and 3 are allowed. If only one is allowed, there is no realization at any length. The R≥3 theorem and the two-extreme R=2 case have hand proofs; the one-extreme R=2 conclusion uses the small exact finite sweep certificate below, not finite sampling in m or N.

## Crossing accounting

Write k=N−2m. At each offset the extra positive and negative incidences form exactly k canceling pairs in total. Subtract 1 from each column coordinate. A row/column incidence of offset t has layer length |t−1|. The total length of all cycle edges is therefore L=2m+2Σ|t_i−1|, where t_i are the k canceling-pair offsets.

Put W=max layer−min layer+1, counting both rows and shifted columns. Each layer holds at most one row and one column, so W≥N. Across each cut between two successive layers in the hull, the bipartite cycle crosses an even positive number of times. Thus L≥2(W−1)≥2(N−1), and Σ|t_i−1|≥m+k−1. For m=2R−2 this rules out k=0, and also k=1 if R≥3. In the residual R=2, k=1 case, it forces that sole extra offset to have radius 2 and L=2(N−1), whence both layer sets fill the hull. The negative matching is then a permutation with exactly one nonidentity edge, impossible.

For k=2, the sum of the two radii is at least 2R−1. If it equals 2R−1, again L=2(N−1), so both layer sets fill the hull. This is impossible since the two nonzero shifts in the negative permutation have distinct magnitudes R and R−1, but their sum must be zero. Thus both extra offsets attain radius R. In this case L=2N, giving the precise defect identity
```
2 = 2(W−N) + Σ_c (crossings(c)−2).
```
Consequently either the hull has exactly two missing row/column vertices and every cut has two crossings, or the hull is full and all cuts except one have two crossings, with the exceptional cut having four.

## Excluding two extra pairs

View the negative matching as arcs from row layers to shifted-column layers; the alternating traversal reverses these arcs. There are just two nonidentity negative arcs. A layer appearing only as a source of such an arc cannot have a column, since there is no remaining way to match it negatively; a layer appearing only as a target cannot have a row. Four distinct exceptional endpoints therefore give four missing vertices, contradicting the defect identity.

**Same sign.** By reflection, the negative arcs necessarily form the chain x→x+R→x+2R. Its endpoints supply the two missing vertices, and all cuts have two crossings. Every cut of the chain has one negative crossing, so it has just one positive crossing. Identify the row and shifted-column vertices within each full layer, including the chain midpoint. In these virtual layer coordinates the positive matching consists of a path from x to x+2R and a collection of directed cycles. No positive directed cycle can cross a chain cut: such a cycle would cross the cut at least twice. In particular a positive cycle cannot contain x+R, since a positive edge has nonzero length and both cuts adjacent to x+R belong to the chain. The midpoint must therefore lie on the positive path. In the actual cycle the midpoint's virtual row/column identification is split, and the two exceptional negative arcs, traversed backwards, join the sink to the midpoint row and the midpoint column to the source. They close the two pieces of the positive path separately. This contradicts a single cycle. This proof also works at R=2.

**Opposite signs.** The two nonidentity negative arcs must instead be reciprocal, exchanging x and x+R; their row and column layer sets are equal. Each of the R cuts between these endpoints already has both negative crossings. If the hull is full, at least R−1 of those cuts block every positive edge, yielding at least R nonempty positive parts. If the hull has two holes, they form one layer missing both vertices. All R cuts then block positives, so the R+1 parts include at least R nonempty ones. In both cases the positive matching is a permutation of this common layer set with at least R cycles. The actual row permutation follows a positive edge then reverses a negative edge, so it is the positive permutation left-composed with the transposition (x,x+R). A single transposition can decrease the number of cycles by at most one. Thus R≥3 forbids a single alternating cycle with k=2.

## Sharp three-extra construction at all R≥3

Reflect the menu if necessary so t=R+1 is available. A block (a,b,l) means first traverse the row-permutation edge with positive offset a at the current row and negative offset b at the new row (difference a−b), then |l| ordinary row steps of sign l, with offset pair (2,1) for +1 and (0,1) for −1. Use these six blocks in order, starting at row 0:
```
(t,1,R−3), (t,1,−(R−3)), (t,1,R−2),
(2,t,−1), (2,t,−1), (2,t,−(R−1)).
```
The six intervals of rows reached by those blocks (each including the first row after its exceptional edge) are
```
[R,2R−3], [2R,3R−3], [3R,4R−2],
[3R−2,3R−1], [2R−2,2R−1], [0,R−1].
```
At R=3 the first two are singletons. They are disjoint, partition 0,…,4R−2, and the final row is 0, so the prescribed row orbit has length N=4R−1. Negative columns shifted by −1 ordinarily equal the row. The three extraordinary negative destinations y=3R−1,2R−1,R−1 replace their columns with y+R=4R−1,3R−1,2R−1 respectively. These are distinct and do not collide with unchanged columns. The matching equation guarantees that the positive columns are precisely the same columns in the specified traversal. There are m=2R−2 ordinary downward steps giving plus offset 0 and m−3 upward steps; the three other plus-2 incidences occur on the last three exceptional edges. Both signs use t three times; all other negative offsets are 1. This is the required profile at k=3.

## Radius two

With both extrema, the following certificate specifies rows in cyclic order and their positive and negative offsets at those rows:
```
rows   0  2  3  4  5  1
plus   3  0  2  2 −1  0
minus  1  1 −1  1  1  3
```
Rows are distinct; each positive column equals the next row's negative column; the columns are distinct. The above lower bound excludes k≤1. Without both extrema, reflection reduces to the menu {0,1,2,3}. The certificate gives p0−p3≤1 for every single signed cycle in this menu, regardless of cancellations or length; the target m=2 instead has p0−p3=2.

For the certificate, sweep integer rows in increasing order. For each of the four future-available columns store which of its positive/negative incidences has been used (bit mask 0,1,2,3), and pair the columns that are endpoints of open alternating paths. On selecting offset pair a,b at a row, require available slots and a≠b. If neither column is an endpoint, create an open path; with one endpoint, extend it to the new column; with two endpoints from different paths, join the paths; with paired endpoints, accept only if it closes the last remaining path and stop. On any nonterminal transition (including a skipped row) drop the leftmost column and shift; the dropped column must not have a lone used sign, since no later row reaches it. This completely represents finite single cycles: each processed component is a path until final closure, and a premature component closure cannot later join another. Starting with four empty columns gives 12 reachable states and 39 edges (including skipped transitions and terminal closure). The included verifier regenerates them and checks on every edge the potential difference inequality Δ(p0−p3)≤h(v)−h(u). The initial potential is 0 and terminal potential 1. Telescoping gives the claimed bound. Swapping edge signs also gives the symmetric invariant |p0−p3|≤1. This is an exact graph certificate by executable arithmetic, not a Lean certification of the physical sweep.

The replay checks this 12-state potential and directly checks the six-block witnesses at all integer radii 3,…,512 plus the radius-two literal certificate. The algebraic construction above, not the finite replay, proves all radii.
