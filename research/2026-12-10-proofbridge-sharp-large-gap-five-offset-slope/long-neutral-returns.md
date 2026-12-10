# A symbolic family of long neutral returns, and the sharp large-gap excess slope

Let a≥2 be an integer, D=a+1, T=a+2. Write N(a,m) for the minimum row count of a simple connected alternating cycle on {0,1,a,D,T} with signed profile (am,−Dm,0,m,0). For every n≥1 and every a≥5n+7 there is a repeatable neutral return at the same frontier, with winding gain b=4n+4 and row cost bD+5n+6. In particular, for m−1=bq+s and 0≤s<b,
$$
N(a,m)\le Dm+(5n+6)q+\lceil3s/2\rceil.\tag{1}
$$
The return is explicit, with no finite search in its proof; the independent literal checker is a regression and checks finite repeated compositions. This gives an upper, not an exact finite minimum or fixed-gap slope. The numerical a=10 asymptotic result is not used.

Combining (1) with proofbridge-2026-12-10-2200-five-offset-uniform-slope-one-quarter.md yields a sharp large-gap asymptotic. Even without presupposing the existence of a fixed-gap slope, both
$$
\lim_{a\to\infty}\liminf_{m\to\infty}
 \left(\frac{N(a,m)}m-(a+2)\right),\quad
\lim_{a\to\infty}\limsup_{m\to\infty}
 \left(\frac{N(a,m)}m-(a+2)\right)
$$
are exactly **1/4**. Namely for each a≥12 take n=⌊(a−7)/5⌋. The excess asymptotic lower bound is 1/4 and the upper is (5n+6)/(4n+4)−1=1/4+1/(4n+4).

## 1. Explicit interleaved constituents

Use integers z to encode rows R(r)=2r and columns C(c)=2c−1. The ordinary arrows +0 and −1 both decrement z by one. Set J=2a+1; a +D arrow has jump J, a −D jump −J, a −a jump 1−2a. A same-kind down smoothing jumps −2. A pair (z,Δ) in a list below means the directed jump z→z+Δ, then consecutive ordinary decrements to the next listed z (wrap cyclically). The whole list for each constituent is translated by its own even shift in the z-coordinate. All entries in a list are traversed in their displayed order.

Put p=2n+2 and d=n+2. The constituents in order are S, L₁,…,L_{p−1}, P, M₀,…,M_{n−2}, F, B₁,…,B_d; the M block is empty for n=1. There are m₀=4n+5 constituents. Their shifts and lists are:

| Constituent | Even shift | Jump list (local source, displacement) |
|---|---|---|
| S | 0 | (0,J), (2a−3,1−2a), (−2a,J) |
| L_j | U_j=2+2(j−1)D | (0,J), (2a,J), (4a−3−4j,1−2a) |
| P | U=2+2(p−1)D | (0,J), (2a,J), (4a,J), (4a+2n+5,−J), (2a+2n+3,1−2a) |
| M_j | V_j=U+4a+2n+2+2ja | (1,−J), (h_j−2a,J), (h_j,J), (h_j+2a,J), (2a+3,−J), with h_j=−2n+2j |
| F | W=U+4a+2n+2+2(n−1)a | (1,−J), (−2a−2,J), (−2,J), (2a−2,J), (4a−2,−2), (2a+1,1−2a) |
| B_j, j<d | X_j=W+6a−2+(j−1)(4a−2) | (1,−2), (−2,J), (2a−2,−2) |
| B_d | X_d | (1,−2), (−2,J) |

Signed parity is immediate: positive J jumps start even, both negative long jumps start odd, and ordinary decrement arrows alternate row/column when used. For each label K_i below, i is the zero-based jump index in constituent K; the interval is [next source,current jump endpoint], both endpoints included. These are exactly the constituent's vertices, since the forward jump followed by the ordinary chain visits its endpoint and each site down to the next source.

| K | Intervals in jump-index order, before adding its shift |
|---|---|
| S | [2a−3,2a+1]; [−2a,−2]; [0,1] |
| L_j | [2a,2a+1]; [4a−3−4j,4a+1]; [0,2a−2−4j] |
| P | [2a,2a+1]; [4a,4a+1]; [4a+2n+5,6a+1]; [2a+2n+3,2a+2n+4]; [0,2n+4] |
| M_j | [h_j−2a,−2a]; [h_j,h_j+1]; [h_j+2a,h_j+2a+1]; [2a+3,h_j+4a+1]; [1,2] |
| F | [−2a−2,−2a]; [−2,−1]; [2a−2,2a−1]; [4a−2,4a−1]; [2a+1,4a−4]; [1,2] |
| B_j, j<d | [−2,−1]; [2a−2,2a−1]; [1,2a−4] |
| B_d | [−2,−1]; [1,2a−1] |

Every listed interval is nonempty for a≥5n+7. To verify disjointness, their increasing order after translation is listed next. For clarity, bracket indices are interval indices, not constituent indices.

* Start with S[1], S[2], L₁[2], S[0], L₁[0]. For j=2,…,p−1 append L_j[2], L_{j−1}[1], L_j[0]. Append P[4], L_{p−1}[1], P[0]. All consecutive gaps (next lower endpoint minus old upper endpoint) are 1, except the first gap 2 and the gap P[4]→L_{p−1}[1] equal to 2a−10n−13≥1.
* If n=1, append F[0], P[3], P[1], F[1], F[5], P[2], F[2]. The consecutive gaps starting at P[0] are 1, 1, 2a−2n−4, 1, 2, 1, 1.
* If n≥2, define M_{n−1}[0] to mean F[0] only in the following order. Append M₀[0], P[3], P[1], M₀[1], M₁[0], M₀[4], P[2], M₀[2]. The gaps starting at P[0] are 1,1,2a−2n−4,1,1,1,1,1. For i=0,…,n−3 append M_{i+1}[1], M_{i+2}[0], M_{i+1}[4], M_i[3], M_{i+1}[2], all unit gaps. Then append F[1], F[5], M_{n−2}[3], F[2], with gaps 1,2,1,1.
* In either case then append F[4], F[3] (gaps 2,2). For j=1,…,d−1 append B_j[0], B_j[2], B_j[1], with gaps 2a−3,2,2. Finally append B_d[0], B_d[1] with gaps 2a−3,2.

This list exhausts the interval table. It proves that each constituent is a simple cyclic list of arrows and that their vertex sets are pairwise disjoint.

## 2. Join the path, and compute exact signs and row count

At each adjacent constituent pair exchange the destinations of the two designated arrows. The designated arrows are as follows; all indices are zero-based in the jump lists.

* In the p links on S→L₁→…→L_{p−1}→P, the first pair uses S jump 0 and L₁ jump 0. The other pairs use the lower L jump 1 and the next constituent's jump 0. Their source z coordinates are successive rows (difference two). Thus these two +D arrows become original +T at the lower row and +a at the higher row.
* In the n links on P→M₀→…→M_{n−2}→F, use the lower P jump 3 or lower M jump 4, and the next constituent's jump 0. Their source coordinates are consecutive columns, the lower constituent using the higher column. The exchange replaces two −D by original −T at the lower row and −a at the higher row. To check the n=1 endpoint or the first link for all n, the two unexchanged source z positions are V₀+3 and V₀+1, setting V₀=W if n=1. At later M links the source positions are V_j+2a+3 and V_j+2a+1.
* In the d links on F→B₁→…→B_d, use lower F jump 4 or lower B jump 2, and higher B jump 0. In each pair the lower source is R(r+1), with old destination R(r), and the higher source is C(r+T), with old destination C(r+D). The exchange gives original +a and −T. The row anchors r for the two cases are W/2+2a−2 and X_j/2+a−2. The next B shift indeed puts its jump-0 source at C(r+T).

All swapped source positions are distinct. Along this path the destination exchanges join disjoint directed circles sequentially into one, and exchanges at disjoint sources commute. This gives one genuine directed alternating bipartite cycle without losing vertex distinctness. Before exchanging, there are 2p+3n+3+d positive D arrows. The p ++ exchanges remove 2p, leaving 3n+3+d=m₀, and all negative D arrows are removed by the n −− exchanges. Exceptional positive a arrows number p+d, and negatives number n+(p+2), the (p+2) being the original unmatched negatives at S, L, P and F. These counts agree since d=n+2. Positive T arrows number p and negatives n+d=p. The remaining arrows use +0 and −1 only. Since total signed count and signed offset moment are zero on a closed alternating cycle, their signed counts are m₀a and −m₀D. There are precisely (p+d)+p=5n+6 canceled pairs, so the row count is m₀D+5n+6.

## 3. Cut at the same frontier and repeat

Use the row-sweep frontier H with only live columns 0 (minus role used) and a−1 (plus role used) relative to the cut. The two used roles are joined by a single open path, and all retired columns are behind the cut. For the first cut, the smallest two rows are −a,−a+1, with row arcs (D,1),(0,1). They are unaffected by any exchanges, by the jump lists and their interval order. Their cut is at −a+2 and its live roles are H.

For the last cut put x=X_d/2. The final B_d intervals are [2x−2,2x−1] and [2x+1,2x+2a−1]; all other intervals precede them. The last a−1 rows are ordinary I=(0,1) at x+1,…,x+a−1, since they are strictly interior rows of the final ordinary decrement chain and no swap chooses their row sources or adjacent ordinary sources. The cut is c=x+1. Among columns at or beyond c, the interior suffix columns have both incident rows in the suffix. Column c has its minus role from the inverse down exchange to a prefix row and its plus role as the first I. Column c+a−1 has its plus role from the prefix +D at row x−1, and its minus role from the last I. No other prefix edge reaches a live column. At both cuts there cannot be a closed prefix component, because the entire prototype is a single cycle. The two live endpoints are therefore joined by the unique prefix path.

Removing the initial two rows and the terminal I^{a−1} removes exactly the primitive winding-one word, of row cost D, while leaving a word from H to translated H with the retained gaps. Repetition is valid: all offsets are nonnegative, so retired columns cannot be accessed again; each copy acts on the same two-role path and produces the same frontier translated. Thus each copy gains 4n+4 winding, costs (4n+4)D+5n+6, and preserves connectivity. For the residual s use the old two-winding V₁Z and one-winding W returns (proofbridge-2026-12-10-1830-five-offset-two-winding-return-README.md, SHA-256 840f7f53939bd9bd315395b3e95e14f3a2172f7fb87ad3a36c59dad5f8c6008e), costing surplus 3 per two and 2 per one. This proves (1).

The standalone proofbridge-2026-12-10-2200-five-offset-long-neutral-returns.js checks simple cycles, all signs, exact cancellation histograms, crossing sign inventory, and both H cuts from literal coordinates. It also independently reconstructs cycles with two and three repeated copies using their absolute row shifts. Run `node long-neutral-returns.js` or set `N` and optionally `GAP` for a single instance; `ROWS=1` prints its literal rows. These checks are regressions, not the proof of the infinite parameter domain. No Lean formalization is claimed.
