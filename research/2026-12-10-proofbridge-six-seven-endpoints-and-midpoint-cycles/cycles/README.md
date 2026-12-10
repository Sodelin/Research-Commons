# Exactly when a midpoint profile costs one extra row

Nolan Downard and Dot, December 10, 2026. Use a finite menu of integer offsets for one alternating simple bipartite cycle. A selected row has one plus and one minus edge. Both signs must use precisely the same set of columns, once per column. The signed profile is the plus offset histogram minus the minus histogram; write N for the minimum selected rows (the edge length is 2N).

Suppose the menu contains a midpoint triple u,u+g,u+2g, with integer g>0. Consider the signed profile (m,-2m,m) on this triple and zero at all other offsets. For m=1 the exact minimum is 2. For every m>=2:

**The exact minimum is 2m+1 if and only if an allowed offset t satisfies either t-u not divisible by g, or |t-(u+g)|>m g.** If no such offset exists, any connected realization requires at least 2m+2 rows (and this theorem does not claim it exists).

Thus any off-lattice bridge gives the exact one-row surplus for all m, even if that offset is outside the span of the triple. If the whole menu lies on the original lattice u+gZ, let R be the maximum of |t-(u+g)|/g over allowed offsets. The one-row surplus occurs precisely for 2<=m<R. **Equality at the cutoff does not work:** at |t-(u+g)|=m g an exceptional negative column repeats, even though the relevant row strands can be disjoint.

## Lower bound and forced one-pair form

Translate offsets so u=0. Write a_r,b_r for the positive and negative offsets of row r, and let f(r) be the row whose negative column is r+a_r. Then f is a permutation and a single alternating cycle is exactly one orbit of f. Its steps are f(r)-r=a_r-b_{f(r)}.

For each offset, the two histogram counts share their minimum number of canceling pairs. Summed over the menu, the number of these pairs is N minus half the profile L1 norm, here N-2m. At N=2m all minus offsets are g and all plus offsets are either 0 or 2g, hence every step is ±g. A simple cycle of such steps must have length two: closure requires a sign change, and a sign change returns immediately to the previous row. The two-row primitive is directly realized by rows 0,g with labels (2g,g) and (0,g). Thus m>=2 requires at least one extra row.

At N=2m+1 there is exactly one canceling pair, at some allowed offset t. If t=g, all minus offsets are g, and the unique plus-g row maps to itself. If t=0 or t=2g, only one minus offset is not g. Its incoming step is either zero (a self-loop) or one exceptional step ±2g. The remaining single simple path uses both +g and -g for m>=2, impossible because a sign change repeats a row. It remains to treat t not in the triple.

## Classification with t outside the triple labels

There are exactly two exceptional steps: one from the unique plus-t row, of increment delta=t-g, and one into the unique minus-t row, of increment a-t for a=0 or 2g. If both exceptional labels were matched in one step, it would have increment zero and form a self-loop, so these are distinct steps. Delete them from the cycle. The two remaining normal paths are individually monotone, since their steps are ±g. Both signs occur among the normals for m>=2, so one path goes up and the other goes down.

Place the plus-t row at coordinate zero. Call the normal path immediately following that exceptional step P. It starts at delta. Let y be the destination of the other exceptional edge, i.e. the unique minus-t row. Negative-column injectivity requires that the row y+delta not occur elsewhere: it would have a normal minus-g edge in the same column, since y+delta+g=y+t.

Two cases are impossible independent of delta. If a=0 and P goes up, P has m steps, y=(m-1)g and y+delta is the penultimate row of P. If a=2g and P goes down, P has m steps, y=-(m-1)g and y+delta is once again the penultimate row of P. These are column collisions. The other two cases are reflections of each other under row r↦-r, column c↦2g-c (which sends offset t to 2g-t). Thus it suffices to consider a=2g and P going up, with m-1 steps.

In this surviving case the two row strands are

    E = {0,g,...,mg},    O = {delta,delta+g,...,delta+(m-1)g},

and y=mg. They are disjoint automatically if delta is not divisible by g. If delta=dg, the row intervals [0,m] and [d,d+m-1] are disjoint exactly when d>=m+1 or d<=-m. The additional negative-column test y+delta not in E excludes d=-m. The test cannot fail inside O since y+delta is one g beyond O. Thus the surviving lattice condition is |d|>m, proving necessity of the strict cutoff.

## Explicit attaining ladder

Reflect if needed so delta>0 and take the rows E_j=jg (0<=j<=m) and O_j=jg+delta (0<=j<m). Their plus/minus labels are respectively:

    E_0: (t,g);   E_j (1<=j<m): (0,g);   E_m: (0,t);
    O_j (0<=j<m): (2g,g).

The rows are distinct under the asserted criterion. Plus columns on E_j for j>=1 are g,2g,...,mg. The plus column on E_0 is g+delta and those on the O rows are 2g+delta,...,(m+1)g+delta. Within each strand these are distinct, and across strands they differ in residue modulo g or the shifted ones lie strictly above mg. The negative columns are the same sets, exactly once: E_0,...,E_(m-1) supply g,...,mg; O_0,...,O_(m-1) and E_m supply g+delta,...,(m+1)g+delta. The induced row permutation is

    E_0 -> O_0 -> ... -> O_(m-1) -> E_m -> E_(m-1) -> ... -> E_0.

It is one simple cycle, with the required signed profile plus one canceling pair at t. This proves sufficiency and exactness.

## Examples and replay

For consecutive-five offsets, take u=0,g=2 and t=3. The ray with full signed profile (m,0,-2m,0,m) has N=2m+1 for all m>=2, although its disconnected sign-count optimum is 2m. For the lattice menu {0,1,2,4} with g=1 and center 1, t=4 qualifies at m=2 but not m=3, the strict boundary. More generally one off-lattice offset works no matter how far outside the triple it lies.

Run node verify.js. It exhaustively compares the criterion with all traversal sequences of the one-pair signed offset histograms for 645 small choices of (g,t,m), examining 212,170 words; row and column uniqueness are tested separately. It also directly checks 1,011 literal ladders with shifted, reflected, larger, and out-of-span offsets. The exact arbitrary-menu classification is the hand argument above, not extrapolation. No Lean coverage is claimed by this packet.
