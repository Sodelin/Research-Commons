# Uniform exact minimum for the unrestricted lattice midpoint

## The theorem

Normalize the midpoint triple to 0,1,2 in a finite integer offset menu S and let R=max_{t∈S}|t−1|. For every R≥5 and m≥1 the minimum number of selected rows in one simple alternating bipartite cycle with signed histogram (m,−2m,m) at 0,1,2 and zero elsewhere is
```
N = 2m + ceil((m−1)/(R−2)).
```
This permits all offsets on both sides of the midpoint. The edge length is 2N. Combining with the [previously verified complete menus at R=3 and R=4](https://github.com/Sodelin/Research-Commons/blob/7aeacd7e0f41b7fb752b1d20b24b9b439a4d7f7c/research/2026-12-10-proofbridge-all-central-and-all-length/full-radius34-midpoint.md) gives this formula for every R≥3. The new lower bound is a hand reduction to one fixed finite transfer certificate, with 7,113 reachable states independent of R, menu size, m, and N. This is not a finite sample of radii, nor a claim of a fully Lean-verified physical reduction.

The upper witness is the explicit all-k six-block generalization in the [earlier all-length midpoint proof](https://github.com/Sodelin/Research-Commons/blob/7aeacd7e0f41b7fb752b1d20b24b9b439a4d7f7c/research/2026-12-10-proofbridge-all-central-and-all-length/sparse-midpoint-all-length.md). The upper part of that result never needed its one-sidedness assumption: it uses only 0,1,2 and one outer offset, reflected if necessary. We prove the new lower bound here.

## Cut and defect bookkeeping

Write N=2m+k. At each offset, cancel equal positive and negative counts first; in total this leaves k canceled pairs, of radii r_i=|t_i−1|. Translate each column layer down by 1. The two matchings P and Q (positive and negative) then have jumps t−1 from row layer to shifted-column layer. In the oriented cycle use P forward and Q backward. Let W be the number of integer layers in the common hull, and x_c the number of cycle edges crossing the cut between layers c and c+1. Each x_c is positive and even in the hull, with half u_c=x_c/2 traversing each way.

Set e=Σ_c(u_c−1) over the hull. The total projected lengths of the edges equal 2m+2Σr_i by the signed profile, hence
```
m+Σr_i = W−1+e.
```
Let q=Σ_i(R−r_i), and z be the number of wholly empty layers in the hull. The nonidentity negative arcs form a graph on layers of indegree and outdegree at most one. If it has p path components with at least one arc, their endpoints account exactly for the layers with one missing row/column (the starts lack columns and the ends lack rows); every other missing slot lies in a wholly empty layer. Indeed an unpaired outgoing nonidentity source's column, if present, would need a negative incidence but can have neither a nonidentity arrival nor an identity match. The corresponding argument holds at sinks, and conversely a layer with only one occupied slot must supply such a source or sink. Thus W−N=p+z, and
```
k(R−1)+1−m = q+p+z+e.                        (1)
```

Call a negative arc **long** if its radius is at least R−1≥4; the other nonidentity negative arcs are **short**. Let L,a,b be the numbers of canceled pairs with long radius, nonzero short radius, and zero radius, respectively. The negative matching has L long arcs, a short arcs, and b canceled zero arcs in addition to the 2m target midpoint arcs. The positive matching has exactly b midpoint edges (zero layer length). In particular
```
k=L+a+b,              q≥2a+Rb.
```
Let p_L be the number of path components of the long negative arc graph, and mark a layer precisely if it has one incoming and one outgoing long arc. The number J of marks is L−p_L, because every long path loses one from its number of arcs and every long cycle loses none. A long path's source is either a source of a full nonidentity negative path, or the target of a short negative arc, so p_L≤p+a. We will prove
```
J ≤ e+z+b.                                   (2)
```
Then L≤p+a+e+z+b, and the right side of (1) is at least L+a+(R−1)b≥k. This yields m≤k(R−2)+1 and the desired lower bound.

## Five mark types and conservative capacities

A mark is straight right, straight left, turn right, or turn left, according to the two long matching arcs at its row and shifted column. A straight right or left mark has one incident arc on either side and both arcs point in that common matching direction; a turn has its two arcs on one side and they point differently. The fifth type is unmarked.

At each marked endpoint, retain only the first two cuts of each incident long arc, in the direction away from that endpoint. No physical arc is double counted by this truncation: its length is at least four, so the two two-cut endpoint portions are disjoint when both are retained. For each cut let A count the retained rightward negative matching crossings and B the retained leftward ones. At the cut between c and c+1 they depend only on mark types at c−1,c,c+1,c+2. The mark-to-side contributions (A,B) are
```
type             left       right
unmarked         (0,0)      (0,0)
straight right   (1,0)      (1,0)
straight left    (0,1)      (0,1)
turn right       (0,0)      (1,1)
turn left        (1,1)      (0,0)
```
Because the actual cycle reverses Q, the positive matching has at most u−B available east crossings and at most u−A available west crossings at this cut. Let `u'` be u capped at max(1,A,B)+1. This preserves whether u=1 and whether either conservative availability is zero (if u>max(1,A,B), both are positive). Hence all rules below can be tested from `u'`, with values max(1,A,B) or one more. Capping can only decrease the sum of u−1. Outside the occupied hull pad by unmarked layers with u=1.

Let Z at a layer be 1 when it is wholly empty inside the hull, or hosts a positive zero jump. Otherwise Z=0 (also outside the hull). The sum of Z is z+b.

### Necessary local rules

1. If both adjacent cuts have no conservative availability in either direction, an occupied layer can only have a zero positive edge. Thus Z=1.
2. At a marked layer without Z, a positive incoming edge needs available east capacity on the left or west capacity on the right. A positive outgoing edge needs west capacity on the left or east capacity on the right. If either need fails, Z=1 is required.
3. If a straight marked layer has both adjacent u=1, it requires Z=1. To see this for a straight-right mark at y, each adjacent cut has a westward negative crossing in the actual traversal, so the only remaining crossing is eastward. In the absence of a zero positive edge, the positive outgoing edge at row(y) must go right and the positive incoming edge at col(y) must arrive from the left. Together with the prescribed negative edges, this exhausts the right cut with incidences of row(y) and the left cut with incidences of col(y). No edge bypasses y, and the row and column there are not matched to one another. The union cycle would disconnect into layers to the left plus col(y), and layers to the right plus row(y). A reflection proves the left case.
4. Two adjacent straight marks with opposite directions and with u=1 at both **outer** cuts require Z=1 at both marked layers. For example take x straight right and y=x+1 straight left; the other order follows by inverting both matchings (interchanging row and shifted-column vertices). The prescribed negative matching arcs are L→x→R and R'→y→L', with L,L'<x and R,R'>y, since they are long. The two crossings on each outer cut are exactly those incident negative arcs. No positive can leave the two layers x,y. The positive matching restricted to them must be the identity at both or a swap. Identity gives Z=1 at both. Under a swap, row(x)→col(y) links only the right negative entrances/exits, and row(y)→col(x) links only the left ones. No other edge can cross an outer cut, and all four prescribed crossings terminate at one of x,y; none bypasses both. Thus the left layers plus col(x),row(y) and the right layers plus row(x),col(y) are disconnected. Both parts are nonempty by the long arcs. The swap cannot occur in a single cycle.

Each use of u=1 in these arguments concerns real cuts inside the hull, since the straight long arcs extend across the indicated cuts. The padding merely allows blank boundary states for the certificate.

## Finite transfer check

At cut c store the four mark types at c−1,c,c+1,c+2, the capped half-counts at cuts c−1 and c, and Z on layer c. On a step slide the mark tuple, choose the next capped half-count at c+1 and Z on layer c+1, and enforce the four local rules for that layer and the adjacent pair c,c+1. Charge
```
(capped half-count at cut c+1 − 1) + Z(c+1) − [layer c+1 is marked].
```
Each feasible finite geometric cycle, with sufficient blank rows padded on both sides, gives a closed walk from the blank state to itself. The bound (2) follows if its charge is nonnegative: the capped excess sum is no larger than e, and the other terms total z+b−J.

The standalone companion JavaScript exhausts the reachable states and verifies an integer potential h with h(blank)=0 and
```
h(destination) ≤ h(source) + charge
```
on every generated edge between them. The second full pass checks closure and each inequality; the label-finding relaxation is not trusted as a proof without that pass. Telescoping gives nonnegative charge for every blank-to-blank walk, at any length. This is one fixed finite cut grammar (nominally 45,000 states, 7,113 reachable), not a sweep over growing menus or multiplicities.
