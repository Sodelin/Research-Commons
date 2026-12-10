# Three-mark pruning in the remaining ordinary-pair winding-six branches

Let a≥2 and prescribe the adjacent five-offset profile (am,−(a+1)m,0,m,0). Let m≥6 be even. Suppose k=m+1 cancellation pairs, c_a=c_T=m/2, and the remaining pair is at 0 or 1. Then:

* No such histogram is possible for any even m≥14.
* In the residual C=m−1 crossing branch, if there are two up crossings and the extra pair is at 0 then m≥10; if the extra pair is at 1 then m≥8.
* At m=6, necessarily C=5 and at most one up. If there is no up, the unmatched edges are exactly negative a and positive T. If one up is present, the choices of unmatched signs are (−a,−T), (−a,+T), or (+a,+T). These are necessary conditions only; no assertion of existence, exact minimum, or of closure of the exceptional-label histograms is made.

Here C is the number of paired crossings, and T=a+2, D=a+1. This note is a hand strengthening of [winding six ordinary pair pruning](winding-six-ordinary-pair-pruning.md). Use the incidence tree, port coordinates, and lone positive-T fact from [verified even-winding saturation obstruction](https://github.com/Sodelin/Research-Commons/blob/99783bdbe15eca6ca581962f38939caed78a5b8e/research/2026-12-10-proofbridge-unrestricted-radial-even-windings-and-6555/even-saturation.md). The first cited hand note already excludes C=m for these histograms; hence all m smoothed vertices below are essential, with C=m−1.

## Three marks and the first bound

Put α=1 if the unmatched a edge is positive, τ=1 if the unmatched T edge is positive, and otherwise use 0. Let p,n,u,d count same-plus, same-minus, up, and down crossings. Counting signs on the two matched exceptional labels gives

    p=m/2−τ−u,     n=m/2−1+α−u,     d=u+τ−α.

Place three marks on the components carrying the two unmatched edges and the new −0 or +1, with multiple marks allowed on one vertex. As each up arm needs a local anomalous support, and its two arms lie in different smoothed components, it cannot be supported by just the two unmatched edges: the only eligible signs are −a,+T, and if those support opposite arms their original edges would themselves cross and so not be unmatched. This is the adjacent-port calculation of the even-saturation proof. Therefore every up link has one endpoint marked by the new −0/+1, and its other endpoint must carry one of the two unmatched marks. The up links in the crossing tree form a star with at most two edges, so u≤2. For u=2 the other two marked vertices are distinct, and both unmatched marks must be eligible: α=0, τ=1.

Retain in the skeleton all same-minus and mixed links, and all marked vertices. Every skeleton component contains a mark or a down link: a nontrivial component containing only same-minus links would otherwise have an essential source with no support, contrary to the decreasing −D chain argument. Joining marked components by the u up links leaves at most 3−u groups of marks (fewer if some marks share a vertex). Thus there are at most 3−u+d skeleton components and at most 2−u+d internal same-plus links. A remaining essential external leaf needs unmatched negative T; extra −0 still enters the upper leaf, and extra +1 is irrelevant to the lower partner column's outgoing edge. So at most 1−τ external same-plus links exist. Therefore

    p≤d+3−u−τ = 3−α,    m/2≤3−α+τ+u≤6.

This proves the m≥14 exclusion.

## Two ups force a shared-component chain

At an up crossing with T row r, the RR up is R(r)→R(r+1), and the CC up is C(r+D)→C(r+T). In a component without eligible marked incidences at an arm's relevant endpoint the only remaining ordinary edge at that endpoint is the one used by the local up triangle, namely −1 at an entering row or leaving column, +0 at a leaving row or entering column. The competing D incidence at that port would use the other arm's occupied incidence. Adjacent same-kind mixed arcs are excluded: another up would give two parallel links, and a consecutive down would reverse precisely the same geometric crossing.

With u=2, the ordinary anomaly is in the central component (both unmatched marks are on the distinct outer vertices). The single anomaly must support both central up arms, one by its row endpoint and one by its column endpoint, since an actual directed incidence cannot be used at two row ports or at two column ports. The central component contains neither of the other two up arms, by the crossing tree.

**Extra pair at 0.** Let the negative zero edge be C(w)→R(w). As the entering incidence of RR up it forces T row w; as the outgoing incidence of CC up it forces T row w−T. With neither unmatched mark on this component the opposite ends are forced ordinary incidences. The resulting central path is

    R(w−1) → C(w−1) → C(w) → R(w) → R(w+1) → C(w+1).

At its first row R(w−1), incoming −1 would need C(w), already used; RR down would need R(w), already used, and no other RR up or unmatched incidence is available. Its incoming must be a smoothed −D from C(w+a). At its last column C(w+1), outgoing −1 would reach R(w), already entered; CC down would reach C(w), already entered, and no other CC up or unmatched incidence is available. It must likewise be a smoothed −D, to R(w−a). These two arcs are distinct (a≥2) and cannot be from the same crossing because in the tree its two arms lie in different components. Thus n≥2; but u=2,α=0 give n=m/2−3. Hence m≥10.

**Extra pair at 1.** Let the positive one edge be R(w)→C(w+1). It leaves the RR up with T row w−1 and enters the CC up with T row w−a. The forced central path is

    C(w) → R(w−1) → R(w) → C(w+1) → C(w+2) → R(w+1).

At C(w), incoming +0 would use R(w), already used; CC down would originate at C(w+1), already used, and no other CC up or unmatched incidence is available. Its incoming must be plus D, from R(w−D). At the last row R(w+1), outgoing +0 would enter C(w+1), already entered; RR down would enter R(w), already entered, and no other RR up or unmatched incidence is available. Thus it uses another plus D. These arcs are distinct. The central component has no unmatched big label, so its horizontal degree-one balance is number of plus D minus number of minus D equal to one (all mixed arcs, +1, +0, and −1 have horizontal increment zero). It needs a minus D, which must come from a same-minus crossing. Therefore n≥1, and m≥8.

## Winding six, zero or one up

For m=6 the preceding arguments forbid u=2. If α=1, τ=0 then d=u−1≥0 would require an up, but neither unmatched sign is eligible to support its second arm. Thus those signs never occur.

If u=0 and both signs are positive, p=2, d=0, and there are no exterior leaves. An internal tree of two same-plus links requires three distinct skeleton components, one for each mark. The positive-T mark would be lone and have no mixed links, impossible by the lone positive-T fact of the cited even-saturation proof.

If u=0 and both signs are negative, p=3,d=0. There are at most two internal links and one external link, so equality forces distinct skeleton components for all three marks and one external upper leaf using the negative-T edge. The −T component cannot contain a nontrivial same-minus subtree, since it would have to be its source, and its decreasing upper-port chain would terminate with +0 then that −T at the external partner column r+D. The terminal upper row r+D is already in the external leaf. Hence the −T mark is a singleton skeleton vertex. As in the corresponding ordinary-D pruning proof, its other plus-D arc at q must be the internal link, and its row interval is [q,q+a]: exactly one +a row jump occurs there, all other row steps being −1. It cannot be lower (upper row q+1 would be in the interval). If it is upper, the partner lower column q+a cannot use −1, −a, or the added −0 if present, since all their target rows belong to that interval; it cannot use −D (disk) or the already used −T. There are no mixed links, and added +1 if present supplies no negative choice. Contradiction. Thus the only zero-up signs are α=0,τ=1.

For one up, the already excluded α=1,τ=0 is the only sign pattern that lacks both eligible unmatched signs; the other three are listed merely as not excluded by this proof. This completes the stated structural pruning.
