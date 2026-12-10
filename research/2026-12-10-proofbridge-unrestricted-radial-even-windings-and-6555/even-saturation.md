# Even-winding saturation obstruction for the adjacent five-offset ray

Let a≥2 be an integer, allow offsets S={0,1,a,a+1,a+2}, and prescribe the signed profile (am,−(a+1)m,0,m,0) in that order. Let N(m) be the minimum number of rows of a simple connected alternating bipartite cycle with that profile. For every even m≥6,

    N(m) ≥ (a+2)m+1.

The previous paired-crossing lower bound at even winding was (a+2)m. The proof also gives two precise statements about smaller even windings in the equality case: if all chosen a- and (a+2)-edges are crossed, then necessarily m=2; if exactly one edge of each is unmatched, then necessarily m≤4. At m=4, equality would have to use exactly one ++, one −− and one down crossing, with unmatched negative a and unmatched positive T. No minimum formula is asserted for m=4. This is a hand obstruction and does not assert a stronger asymptotic slope.

## At the old bound, the smoothed incidence graph is a tree

Write D=a+1 and T=a+2. Use the annular drawing from [the paired-crossing annular drawing](https://github.com/Sodelin/Research-Commons/blob/3a232cf4c52e8d824a2ffc9f2b2a800249210d9d/research/2026-12-10-proofbridge-generic-moment-thresholds-and-five-offset-cycles/five-offset-winding-two.md), with row R(i,j), column C(i,j), deck shift (1,−a), and local crossing between the T edge R0–C1 and the a edge R1–C0, where

    R0=R(i,j), R1=R(i,j+1), C0=C(i+1,j+1), C1=C(i+1,j+2).

Assume N=(a+2)m. The number of canceled pairs is m; the paired-crossing bounds force exactly m/2 pairs at each of a,T and no other canceled pairs. Thus ordinary positives are 0,D, and ordinary negatives are 1. There are m selected a edges and m selected T edges, with equally many positive and negative uses of each. At least m−1 crossings are needed for winding m, and each selected exceptional edge is crossed at most once. The crossing count C is therefore m or m−1.

Oriented smoothing gives r≤C+1 simple annular components with degrees in {−1,0,1} summing to m. Each smoothing changes the component count by one, so r has the parity of C+1. For C=m−1 this makes r=m, all essential of degree +1; for C=m this makes r=m+1, exactly one contractible and all others of degree +1. In either case the abstract graph linking the two final components of each original crossing is connected (undoing all smoothings recovers the original one component) with exactly r−1 edges. It is a tree, and in particular has no loops or parallel edges.

The four oriented local smoothings, using directed row/column endpoints, are:
* ++: R0→C0, R1→C1 (two plus-D arcs).
* −−: C0→R0, C1→R1 (two minus-D arcs).
* Up: R0→R1, C0→C1 (plus T crosses minus a).
* Down: R1→R0, C1→C0 (minus T crosses plus a).

Arcs preserve incoming/outgoing roles at every vertex; their local lifts preserve winding when paths are substituted. All coordinate comparisons below are modulo the deck, taking the indicated local representatives for elementary steps.

## Local restrictions at an upward crossing

Neither upward arm (row-row or column-column) can be immediately continued or preceded by another upward arm of the same kind: their companion arms would also be consecutive by the vertical-coordinate description, creating two parallel crossing links between the same two smoothed components. An adjacent downward arm would reverse the same pair of endpoints and necessarily come from the opposite-sign version of the **same** geometric crossing: the lower row or the lower column determines the pair of original edges. Those two edges cannot be selected twice with reversed signs in a simple cycle. Thus neither case occurs.

If the component containing the RR arm at an up crossing has no unmatched exceptional edge, its incoming edge at R0 must be ordinary negative 1: minus D would have to come from C0, whose outgoing arc is already the CC up arm. Likewise the outgoing edge at R1 must be plus 0, since plus D would target C1 already entered by the CC arm. The two ordinary incidences use the same C(i,j+1), making the component a zero-winding triangle. The CC arm similarly forces a triangle if its component has no unmatched exceptional edge: its incoming plus D would come from R0 (already used by the RR arm), and its outgoing minus D would go to R1 (already entered by the RR arm). Hence the only possibilities are plus 0 and minus 1 through the same R(i+1,j+1). These two triangles, when present, are in distinct components by the tree property.

Consequently C=m admits no up crossings, since it has no unmatched edges and only one contractible component. It admits no down crossings either, by sign balance.

For C=m−1 all components are essential, so the two different components at each up crossing each require an unmatched edge **at one of the adjacent incidences just analyzed**. For the RR arm, an unmatched −T entering R0 or an unmatched +a leaving R1 would duplicate one of the original edges of that crossing with reversed sign. The only eligible unmatched incidences for the RR arm are −a entering R0 from C(i+1,j), or +T leaving R1 to C(i+1,j+3). For the CC arm, +a entering C0 or −T leaving C1 likewise duplicates an original edge. Its only eligible incidences are +T entering C0 from R(i,j−1), or −a leaving C1 to R(i,j+2). The two unmatched edges must be used on distinct arms, so they would be either −a at R0 paired with +T at R(i,j−1), or +T at R1 paired with −a at R(i,j+2). In both cases the two named edges **cross each other** by the paired crossing rule: the a row is one step higher than the T row. They therefore cannot be unmatched. Thus there are no up crossings in this case either.

## Two more reusable incidence facts

Orient every −− edge of the crossing tree from the component of its upper row to that of its lower row. In a smoothed essential component with neither mixed-crossing ports nor unmatched exceptional edges, any upper −− row implies the presence of a lower −− row on the same component. In fact at an upper row the next positive edge cannot be D, which with the incoming minus D would make a zero-winding two-edge loop, so it is 0. Its next negative edge cannot be 1, which would take it to the adjacent lower row of this very crossing in a different component, so it is D. That leads to a minus-D row at strictly smaller physical coordinate. Iterate whenever it is upper. Finiteness and strict decrease imply reaching a lower row. For a contractible component with no mixed or unmatched incidences the same reasoning applies unless a two-edge loop is encountered, in which case it is that two-edge component.

Call a component external if it has no minus-D arcs, no mixed-crossing ports and no unmatched exceptional edges. Whenever it is essential, its negative edges are all 1, and its positive edges are 0 or D. Its row steps are south or east in the lift, and winding +1 on deck (1,−a) forces exactly one east step (+D followed by −1). Therefore an external vertex of the crossing tree has degree at most one and, if the tree has another vertex, is a leaf attached by a ++ crossing. It cannot be the lower ++ arm. Indeed the east step from R(i,j) reaches R(i+1,j) and is followed by a downward run. That run includes R(i+1,j−a+1), which is R(i,j+1) modulo the deck, already the upper row of the other component.

Thus an external leaf is the upper ++ arm. Its row set includes R(i+1,j) because a≥2: after its east step from R(i,j+1) to R(i+1,j+1) it descends. The other, lower +D arm R0→C0 therefore cannot be followed by negative 1, which would enter that leaf's R(i+1,j). It also cannot be followed by a CC up arc (its destination C1 already receives the leaf's +D), nor a CC down arc (its companion RR down arc would have to leave R0, already used by the lower +D). An unmatched negative a would lead straight to the leaf's R1, again impossible. The only remaining possibilities after the lower arm are a negative D returning to R0, which forms a contractible two-edge component, or an unmatched negative T. Distinct external leaves requiring unmatched negative T must use distinct such edges because each such column has only one incoming plus-D port.

## Case C=m: only the possible winding-two exception

As above there are no mixed crossings. The numbers of ++ and −− are equal and positive, say s=m/2. Consider the forest of −− edges only. A source in any nontrivial oriented component of that forest must be the unique contractible vertex: an essential source would have an upper −− row but no lower, contradicting the decreasing-chain fact. Therefore all −− edges form one subtree containing the contractible vertex. The latter is a source there and, by the same decreasing-chain argument, must be a two-edge loop. Hence its one positive edge is D.

Every ++ edge has an endpoint outside that subtree, since an edge within the subtree would form a cycle. Outside vertices are essential external leaves. The lower arm opposite each such external leaf must be on the unique contractible vertex, because there is no unmatched T. That vertex has only one plus-D arc and can serve at most one ++ crossing. Thus s≤1, and m=2 is the only possible even winding in this case.

## Case C=m−1: a first bound of six

All vertices are essential. Put alpha=1 if the unmatched a is positive and 0 otherwise, and tau=1 if the unmatched T is positive and 0 otherwise. Write d for the number of down crossings, and s_+,s_- for same-plus and same-minus counts. Since there are no up crossings, counting matched edges of each sign gives

    d=tau−alpha,    s_+−s_-=1−alpha−tau.

In particular d≤1.

Build the skeleton of the crossing tree by retaining its −− and mixed edges and also retaining any isolated vertex carrying an unmatched edge. Its other vertices are exactly the external leaves. Every component of this skeleton either contains an unmatched mark or contains a down edge. In fact a nontrivial skeleton component consisting only of −− edges with no mark would have an essential source with an upper −− row and no lower −− row. Since it has no mixed ports either, this contradicts the decreasing-chain fact. There are at most two components with a mark, because there are only two unmatched edges. Therefore the skeleton has at most d+2 components.

At most d+1 same-plus edges can join two skeleton vertices, since each must link different skeleton components and the full graph is a tree. Every other same-plus edge attaches an external leaf (a pair of degree-one outside vertices alone would disconnect the tree, which here has at least two essential vertices and active unmatched marks). Each such leaf requires the unmatched negative T by the local leaf analysis and absence of contractible vertices. Thus there are at most 1−tau such edges. Consequently

    s_+ ≤ d+2−tau,
    C=s_++s_-+d ≤ 3d+3+alpha−tau = 2d+3 ≤ 5.

Then m=C+1≤6. The following last restriction excludes m=6.

## A lone positive-T mark cannot be its own skeleton component

Suppose a skeleton component contains the unmatched +T, but neither the other unmatched edge nor any mixed edge. Let M be the smoothed vertex containing +T. If that skeleton component has no −− edges then M has no minus D and hence no plus D: its horizontal winding balance is one, already supplied by the lone +T, and its remaining negative edges are 1. In this case it cannot have a ++ incidence either, and would be isolated in the full crossing tree, impossible.

Otherwise the skeleton component is a nontrivial oriented −− tree. An essential vertex there with an upper −− row and no lower can only be M, by the decreasing-chain fact. Thus M is its unique source and every minus-D row on M is upper. Following the decreasing chain in M must end at the only unmatched +T, leaving its own upper minus-D row r. All upper minus-D rows on M have physical coordinates of the form r+jD with integers j≥0, as each continuation along plus 0 and minus D decreases by D until it reaches r.

The outgoing +T from r reaches column r+T. Its next negative edge cannot be D, because that would reach row r+1, not among the upper rows just described. It is therefore negative 1, reaching row r+D. If M has at least two upper rows then r+D is one of them (it is the last positive-distance row of the decreasing chain from any other upper). At that row the only unusual plus-T role is already used at r, so plus 0 and then minus D return to r. If M has just one upper row, its incoming minus D from column r+D must be preceded by plus 0 at row r+D: the other possibilities plus D or plus T would use the already occupied source r or the already used unique plus-T edge. Again the path returns immediately to r. In both cases the component is the local zero-winding loop

    R(i,j) → C(i+1,j+2) → R(i+1,j+1) → C(i+1,j+1) → R(i,j),

impossible because every component here is essential. This proves the restriction on a lone positive-T mark.

If m=6, the earlier C≤2d+3 inequality requires d=1, so alpha=0 and tau=1. There are no external leaves (they would require negative T). To have C=5 requires s_+=s_-=2; the two same-plus links require three skeleton components. With only one down and two marks, each such component must contain a different one of those three features, so the positive-T mark would be lone without a mixed edge, just excluded. Hence m≤4 in the C=m−1 case. The C=m case already forced m=2, proving the main even bound.

## Further constraint if m=4 attains equality

The case alpha=1,tau=0 is already impossible because d=tau−alpha≥0. If both unmatched edges are positive then d=0 and tau=1, so no external leaf exists. The positive-T mark cannot be lone, so the two marks lie in one skeleton component; there is no other active one. Thus there is no ++ edge, contrary to the required counts at C=3.

If both unmatched are negative, then d=0 and C=3 would require two ++ edges and one −− edge. By the earlier bounds there must be one internal ++ link joining two skeleton components and one external upper leaf supported by the unique unmatched negative T. The two marks are in different skeleton components. Let r be the lower ++ row opposite the external leaf; its column r+D has the unmatched negative T outgoing. The marked negative-T vertex cannot be a −− source: with only one −− crossing, an upper minus-D row there would have to take plus 0 then the unmatched negative T, so that row would be r+D, which is already a row in the external leaf (the successor of its upper +D). Hence the −− crossing lies in the other skeleton component. The negative-T marked vertex itself has no minus D, and horizontal winding balance forces two plus-D rows. One is the lower port at r, with next row r−1 by its unmatched negative T. All other transitions use negative 1, so there is just one east jump (+a) from its other plus-D row p, and all remaining row steps are −1. Its row set is the whole interval [p,p+a]. To join the other skeleton the plus-D port at p must come from the internal ++ crossing. It cannot be its lower port, since the paired upper row p+1 is in the same interval. If it is the upper port, the partner's lower column p+a cannot use negative 1 (this would enter p+a−1 in the interval), nor negative D (zero-winding loop), nor unmatched negative a (which enters p), and there are no mixed edges. It would require the unique unmatched negative T, already used at the external leaf's distinct lower column. Contradiction.

Thus if m=4 attains the old paired lower then alpha=0,tau=1,d=1 and s_+=s_-=1, as stated. No numerical search, slope assumptions, or verification in Lean are used.

Compare the [separate all-odd obstruction](https://github.com/Sodelin/Research-Commons/blob/804fc2da18f9297c9d344882e4d7459e00ca1145/research/2026-12-10-proofbridge-three-axial-rays-odd-winding-and-6555/odd-saturation.md). `EvenPentagonArithmetic.lean` checks the arithmetic consequences of the crossing counts only.
