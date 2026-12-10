# Sharp one-extra threshold for non-midpoint adjacent triples

## Statement

Let a finite integer offset menu contain u, u+g, u+(b+1)g, where g≥1 and b≥2 are integers. On these three offsets require signed counts (bm,−(b+1)m,m), with zero elsewhere. Let N count selected rows of one simple alternating bipartite cycle (the edge length is 2N).

For m=1, the minimum is b+1. For every m≥2 the sign-count lower bound (b+1)m is not connected, and the first possible length, N=(b+1)m+1, occurs **if and only if** the menu contains an offset t with either
```
t−u not divisible by g,  or
|t−(u+g)| ≥ g T,  where T=bm+1−(b−1)ceil(m/2).
```
In the second condition it is enough to consider offsets on the triple lattice; the first condition handles all others. If neither condition holds, this result excludes k=0 and k=1, not all longer cycles. The result also reflects to triples with the larger gap on the left. In particular b=2 gives the sharp strict threshold |t−(u+g)|>g floor(3m/2) for lattice t.

There is a second, more general off-lattice result. For coprime positive gaps a,b, not both one, on u,u+ag,u+(a+b)g with target (bm,−(a+b)m,am), **any** permitted t outside u+gZ gives exact minimum (a+b)m+1 for m≥2. The general non-midpoint same-lattice case with both reduced gaps >1 is not asserted.

These are hand proofs; the optional executable replay independently enumerates one-extra cycles at small parameters and checks direct witnesses across larger finite ranges. It is not a Lean certification of the geometric reduction.

## Model, floor, and arbitrary unequal off-lattice witness

Every row and every used column of a simple alternating cycle has one plus and one minus edge. If the plus offset at row x is A and the minus offset at its next row y is B, then y=x+A−B, since their incident column is shared. Thus one alternating simple cycle is equivalent to one row orbit with mutually distinct rows and mutually distinct plus columns; the latter are the same columns as the minus columns by the transition identity. With N=(a+b)m+k, the signed counts force exactly k matched cancellation pairs, since at each offset its two sign counts equal the positive and negative parts of the target plus the same nonnegative number.

Translate offsets by −u, scale by g, and translate the coordinate origin. At k=0 all used steps lie on the triple lattice, even if the menu contains other allowed offsets. The row moves are −a or +b. Put D=a+b. Each move advances phase by b modulo D, cycling through all phases since gcd(a,b)=1. On rows of a fixed phase, the next-row map is strictly order preserving: two rows differ by at least D, and their move difference can reverse the separation by at most D; equality of successors is excluded by injectivity. Consequently the D-step return is an increasing permutation on each finite phase class and must be the identity. Each orbit has exactly D rows. Thus there are m orbits and no single cycle for m>1. At m=1 the rows 0,…,D−1 and map x↦(x+b) mod D form the primitive cycle; choose plus offset a+b for step +b, offset 0 for step −a, and minus offset a at every row. There are a up steps and b down steps.

For the general unequal off-lattice claim, reflect if needed so b>1. Let t=a+δ be a permitted normalized off-lattice offset, so δ is nonintegral. Start at row 0. Take exceptional pair (t,a), going to δ; then am ordinary (a+b,a) steps +b; then pair (0,t), going from δ+abm to abm−a; then bm−1 ordinary (0,a) steps −a, closing at 0. The two sets of rows are
```
δ + b{0,…,am},      a{0,…,bm−1}.
```
They are disjoint by their distinct lattice cosets. Shift columns by −a. All negative columns equal their row except the destination abm−a of the exceptional minus t; its replacement column is δ+abm−a. It cannot be in the integer row strand and is not in the other strand because b does not divide a (b>1 and gcd(a,b)=1). The transition identity gives the same distinct columns on the positive side. Exactly one t occurs per sign and the remaining counts are the target. Scaling back gives integer coordinates because the original offsets are integers. The sign floor gives minimality.

## One-extra reduction for the adjacent pair of gaps 1,b

It remains to work in normalized integer coordinates with offsets 0,1,b+1 and a chosen lattice cancellation offset t. A connected cycle using only these offsets indeed stays on a common triple-lattice row coset before normalization. Set δ=t−1, c=b−1, and m≥2. The ordinary moves are −1 and +b.

We use the following exact elementary description of a simple ordinary row path containing U≥1 up moves. Break it into U+1 runs of down moves, of lengths d_0,…,d_U, with successive runs separated by one up move. Every d_i≤c: a run of b or more down steps adjacent to an up would revisit a row, on either side of that up. The reached row interval of a run is its starting row down to its ending row, inclusive. The top of the next run exceeds the top of the preceding run by b−d_i≥1. Their intervals are disjoint exactly when
```
d_i+d_{i+1}≤c.
```
Hence these inequalities are necessary and sufficient for the whole ordinary path to be simple. If J=Σd_i is its total down count, then J≤c ceil((U+1)/2)≤cU, by grouping adjacent runs. Its net rise B=bU−J is positive. Its bottom row is the first row minus d_0, and its top row is the last row plus d_U.

The cancellation offset cannot be 1: its plus edge would make a self-transition, since all minus labels would be 1. If t=0 or b+1, exactly one minus offset is not 1 and exactly one row transition is exceptional. It must use the opposite endpoint as its plus label, to avoid a self-transition. Removing it leaves one ordinary simple path. At t=0 its up and down counts are U=m−1 and bm+1. At t=b+1 they are U=m+1 and bm−1. Both contradict J≤c ceil((U+1)/2): in both cases ceil((U+1)/2)≤m and (b−1)m<bm−1 for m≥2.

Now let t be distinct from the triple. There are two different exceptional transitions: the plus t pairs with minus 1 for step δ, and a plus endpoint pairs with minus t for step s−δ, where s is −1 (endpoint 0) or b (endpoint b+1). They cannot be the same transition, since t−t gives zero. Cut these two transitions out of the cyclic orbit. There are exactly two ordinary paths (singleton paths allowed). Collectively they have U=m if s=−1 and U=m−1 if s=b, with bU+s down steps. If both had an up, their combined downs would be at most cU, whereas bU+s>cU (s=−1 uses U=m≥2). Hence all ups are in one path O and the other path E is a pure descending run.

Apply the above run notation to O; its rise is B=bU−J. By closure E has L=B+s down steps, so its row interval has L+1≥B elements. Any inner gap between consecutive row intervals of O has g_i=b−d_i−d_{i+1}−1 integer rows. Since each other d_j≤b−1,
```
B−g_i = b(U−1)−Σ_{j≠i,i+1}d_j+1 ≥ U > 0.
```
Therefore E cannot fit in any inner gap of O and must lie entirely on one side of O. This argument includes m=2 even when a crude diameter estimate would not separate the paths.

## The exact lattice radius threshold

Write T=bm+1−c ceil(m/2). Rotate to start at row 0 just before the exceptional step δ. Shift all column layers by −1. All negative columns then equal their row, except that the start of the second ordinary strand has its column moved by δ. We examine both orders and both s.

1. **O first, s=b.** O starts at δ and ends at δ+B; E is [0,L] with L=B+b. If O lies above E then δ≥B+b+d_0+1≥B+b+1. If O below E, the replacement column is δ+B+b. Because the last O row is below 0 this column is at most b−1<L; it would hit E unless negative, so −δ≥B+b+1. In either case |δ|≥B+b+1=bm+1−J≥T (here U=m−1).
2. **O first, s=−1.** The replacement column is the last O row minus 1. To avoid O it requires d_{U−1}+d_U≤c−1: the gap from the preceding interval's top to the final interval's bottom is b−d_{U−1}−d_U, and otherwise the replacement exactly hits that preceding top. If O lies above E=[0,B−1], then δ≥B+d_0. Group d_1,…,d_U (U=m) into adjacent pairs and, if m is odd, one tail entry. The last-pair condition saves one from the bound c ceil(m/2): for even m that pair is in the grouping; for odd m the unpaired last entry itself is ≤c−1. Thus J−d_0≤c ceil(m/2)−1 and δ≥T. If O lies below E, then −δ≥B+d_U+1≥T, because J−d_U≤c ceil(m/2) by the ordinary adjacent grouping.
3. **E first, s=b.** E starts at δ and ends at δ−L. The replacement column is its bottom plus b, inside E because L=B+b>b. Only the start row of O is removed from the baseline columns; it is not in E. Hence a collision makes this case impossible.
4. **E first, s=−1.** E is [δ−L,δ] with L=B−1, and O starts at −B and ends at 0. The replacement column δ−B is one below the bottom of E. If E lies below O then −δ≥B+d_0+1. If E lies above O, its replacement column must lie strictly above the top row d_U of O, not coincide with it; therefore δ≥B+d_U+1. Both are at least T by the grouping bounds J−d_0,J−d_U≤c ceil(m/2).

These exhaust the possible lattice canceled offsets and prove necessity.

For sufficiency at any integer δ with |δ|≥T, use case 4. Take U=m and choose the down-run vector d_0=0 and d_i=c for odd i, 0 for even i (1≤i≤m) if δ<0. For δ>0 reverse this vector so d_U=0. All adjacent sums are at most c, and J=c ceil(m/2), so B=T−1 and L=B−1. Start at row 0; use (t,1), then L downward ordinary steps, then (0,t), then the chosen O path from −B to 0. For δ<0 the interval E lies wholly below O and the new shifted column δ−B is below E. For δ>0 E lies wholly above O and the new column δ−B is strictly above the maximum of O and one below the minimum of E. Thus all rows and columns are distinct and the one row orbit closes. The combined down count is L+J=bm−1, with the extra plus endpoint 0 on (0,t); the m up steps give exactly m plus endpoints b+1. There is one plus t and one minus t, all other minus labels being 1. This attains N=(b+1)m+1 at both sharp boundaries.

Arbitrary integer menus introduce no extra cases at k=1: just one canceled offset is used, so each choice can be classified separately by the preceding proof. No claim is made here about the minimal length when every offset fails both threshold conditions.
