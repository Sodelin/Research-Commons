# Exact all-length midpoint minimum for one-sided outer offsets

## Theorem

Normalize to a finite integer offset menu containing 0,1,2, and put R=max |t−1|≥3. Assume all offsets t with |t−1|≥R−1 lie on the same side of 1 (this includes a single extreme, but can include the neighboring long offset on that side). At signed profile (m,−2m,m) on 0,1,2, zero elsewhere, the minimum number of rows in one simple alternating cycle is
```
N = 2m + ceil((m−1)/(R−2))      (m≥1).
```
The edge length is 2N. This is a hand theorem. The upper construction alone works for any all-lattice menu containing 0,1,2 and at least one offset of radius R≥3, even without the one-sided hypothesis. No matching lower bound is asserted for the unrestricted two-sided case. An original midpoint triple with spacing g reduces to this model when all offsets lie on its lattice: subtract its lower endpoint from the offsets, shift the column coordinates by that endpoint, and divide by g in the connected lattice coset.

## Lower bound

Let k=N−2m be the number of offset pairs used once per sign beyond the absolute-value profile. Label their radii r_i=|t_i−1|. Subtract 1 from the column layer coordinate. Put W=max layer−min layer+1, write x_c for the number of cycle edges across a cut between successive layers, and put e=Σ_c(x_c−2)/2. Every x_c is positive even because the cycle is connected and closed. Each of the W layers hosts at most one row and one shifted column, whence W≥N. Accounting for total edge length over the layer coordinate gives
```
m + Σ r_i = W−1 + e.
```
In particular with q=Σ(R−r_i),
```
k(R−1)+1−m = q+(W−N)+e.                 (1)
```

Take the matching of negative edges from rows to shifted columns. The cycle itself traverses these in reverse. The nonidentity negative arcs form a directed graph of indegree/outdegree at most one, including p directed path components. Every such path's starting layer lacks a shifted column and its final layer lacks a row, because otherwise no negative matching edge could account for the missing incidence. This gives 2p distinct missing row/column places, hence W−N≥p.

Call a negative arc **long** when its radius is at least R−1. Let L be the number of long canceled pairs (hence of long negative arcs), a the number of nonzero shorter canceled pairs, and b the number of zero-radius pairs. Then k=L+a+b and q≥2a+Rb. Orient the layer order so that all long negative arcs point to the right, as permitted by the hypothesis. Their subgraph consists of monotone directed paths; write p_L for their number and J=L−p_L for the number of internal junction layers (a layer incident with both an arriving and a departing long negative arc). A long path's source is either a source of a full nonidentity negative path or the target of a short nonidentity negative arc, because its row already has a nonidentity match and cannot supply an identity matching incidence. Each short negative arc targets at most one such source. Therefore
```
p_L ≤ p+a.                                                (2)
```

At most b of the J junction layers contain a positive edge of zero layer length, since there are b positive incidences of midpoint offset 1. At every other junction u, at least one of its two adjacent cuts must have x_c≥4. To prove this, suppose both adjacent cuts have x_c=2. The long negative chain contributes one westward crossing in the actual cycle to each, hence the only remaining crossing at either cut is eastward. The positive outgoing incidence at row(u) cannot point left or stay at u, so it consumes the remaining crossing of the right cut. The positive incoming incidence at col(u) cannot come from the right or stay at u, so it consumes the remaining crossing of the left cut. Thus both crossings of the left cut are incident to col(u), and both of the right are incident to row(u). No edge skips over u, no positive edge joins the row and column there, and their negative incidences already go to other layers. Consequently the left layers together with col(u), and the right layers together with row(u), are two disconnected nonempty vertex sets, contradicting a single cycle.

Crucially, the junctions without a positive zero edge can be assigned **distinct** adjacent cuts with x_c≥4. Group their layer indices into maximal consecutive runs. At a singleton run, take either admissible adjacent cut from the preceding argument. Any two adjacent indices in a run of length at least two belong to distinct long paths: successive layers on one long path differ by at least R−1≥2. Each of their long paths has a long incoming and long outgoing arc, so both paths cross each of the three cuts bordering the two adjacent indices. Since all long matching arcs point right (westwards in the cycle), the two westward crossings force x_c≥4 at each of those three cuts. Thus every run of length l≥2 has l+1 admissible adjacent cuts, enough to assign l distinct ones. Adjacent cut sets for distinct runs are disjoint. Each assigned cut contributes at least one to e, so
```
e ≥ J−b.                                                  (3)
```
Combining (2) and (3) gives L=p_L+J≤p+a+e+b. The right side of (1) is at least 2a+Rb+p+e≥L+a+(R−1)b≥k. Therefore m≤k(R−2)+1, the asserted lower bound. The proof does not assume that all canceling pairs have extreme radius.

## Explicit upper bound

The zero-extra primitive cycle for m=1 uses rows 0 and 1, with plus offsets 2,0 and minus offsets 1,1 respectively. For m≥2, choose
```
k = ceil((m−1)/(R−2)),     A = m−1−(k−1)(R−2),
```
so 1≤A≤R−2. Reflect offsets if needed to allow t=R+1. A block (a,b,l) is first the row transition with plus a at its source and minus b at its destination (signed step a−b), then |l| ordinary steps of sign l, each (2,1) if positive or (0,1) if negative.

For k=1 use (t,1,A),(2,t,−(A+1)), starting at row 0. The reached row intervals [R,R+A] and [0,A+1] are disjoint and the final row is 0. The lone exceptional negative destination A+1 replaces its shifted column by R+A+1, beyond the largest row. Its unshifted positive matching follows by construction. Counts give N=2m+1.

For k≥2 use, starting at row 0:
```
(t,1,A), then k−1 copies of (t,1,R−2),
(2,t,−(R−3)), then k−2 copies of (0,t,−(R−3)), then (0,t,−(A+1)).
```
Let d=2R−2 and δ=R−2−A. The first reached upward block is [R,d−δ]. The other upward blocks are [qd−δ+R,(q+1)d−δ] for q=1,…,k−1. The first k−1 reached downward blocks, in reverse order of q, are [qd−δ+2,qd−δ+R−1] for q=k−1,…,1. The last downward block is [0,A+1], returning to 0. All these intervals are disjoint: in spatial order the last interval comes first, followed by the first upward interval, followed by alternating downward/upward intervals for q=1,…,k−1, with gaps at qd−δ+1. The counts of reached rows equal the numbers of row transitions, so the orbit closes with no repeated row except its initial/final row.

Negative shifted columns normally equal the row. At each exceptional negative destination y they equal y+R. For the first k−1 downward blocks, y runs through qd−δ+R−1, q=k−1,…,1, whose images run through (q+1)d−δ+1. The last y=A+1 instead maps to d−δ+1. Thus the replacement columns use precisely the k−1 displayed gaps and one new column kd−δ+1 beyond the largest row, with no collisions. The prescribed transitions identify those same distinct columns with the positive matching in order.

There are A+(k−1)(R−2)=m−1 ordinary upward steps, with one additional plus label 2 at the first downward exceptional step. There are (k−1)(R−3)+A+1=m−(k−1) ordinary downward steps, and the last k−1 exceptional steps provide the remaining plus labels 0. Each sign uses t exactly k times; every other minus label is 1. This proves the formula by construction and the lower bound.

The companion executable arithmetic replay covers a finite sample of the construction for both reflections. It is not required for the general hand proof and does not certify the matching obstruction itself.
