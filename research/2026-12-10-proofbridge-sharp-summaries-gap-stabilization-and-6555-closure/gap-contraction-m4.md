# A finite gap cutoff, and the exact winding-four law at every large adjacent gap

Let a≥2 be an integer and let S={0,1,a,a+1,a+2}. For a simple connected alternating bipartite cycle, prescribe the signed profile

    (am,−(a+1)m,0,m,0) in S order, with m≥1.

A signed coordinate counts positive uses minus negative uses. Write N(a,m) for the minimum row count, and k for the number of canceled pairs of a given realizing cycle, so its row count is (a+1)m+k. The following gap contraction is a hand theorem:

    If a > max(2,4k−m+2), a realization at gap a implies
    one at gap a−1 with the same winding m and each canceled count unchanged.

Consequently, if the profile with fixed m,k is realizable at any gap a≥2, it is realizable at some gap at most max(2,4k−m+2), with the same cancellation histogram. This is a one-way reduction, not an assertion that a contracted witness extends to larger gaps.

For winding four this gives a universal sharp conclusion by a small finite base:

    N(a,4) ≥ 4a+9 for every a≥2, and N(a,4)=4a+9 for every a≥5.

The exact small values a=2,3,4 are not asserted by this packet.

## Lift and safe-phase marks

Use the square-grid annular representation from [the earlier paired-crossing annular model](https://github.com/Sodelin/Research-Commons/blob/3a232cf4c52e8d824a2ffc9f2b2a800249210d9d/research/2026-12-10-proofbridge-generic-moment-thresholds-and-five-offset-cycles/five-offset-winding-two.md). Row R(i,j) and column C(i,j) have physical integer label ai+j, and distinct presentations differ by the deck vector (1,−a). It is the integer **column index** j, not the drawing's shifted geometric center, that is used for the contraction. Offset 0,1,a,D=a+1,T=a+2 has row-to-column index increment respectively (0,0),(0,1),(1,0),(1,1),(1,2). The only geometric crossing pairs a T edge from row R(i,j) with the a edge from row R(i,j+1); the pairs are unique on both sides. For a realizing cycle the deck displacement is m(1,−a), and there are at least m−1 crossings by the oriented smoothing bound.

Call +0 and −1 ordinary; all other selected edges are exceptional for the contraction. For each exceptional edge of vertical index increment d, starting at row phase j modulo a (regardless of its directed sign), mark the deletion phases

    {j,j+d−1} modulo a.

A deletion at row phase r removes rows of phase r and columns of phase r+1. The two marks prohibit deleting either endpoint of the edge. They also ensure the exceptional vertical increment will survive the reindexing described below. For d=0 there are at most two marks, d=1 one, and d=2 two. If a T edge starts at phase j, its crossed a edge starts at phase j+1 and has exactly the same two marks, namely j and j+1.

Let c_0,c_1,c_a,c_D,c_T be the canceled counts. Counts of exceptional edges and marks are: c_0 negative-0 edges at two marks each; c_1 positive-1 edges at one each; both signs of a,T at two each; and m+2c_D edges of offset D at one each. If C is the number of crossings, crossed a edges add no marks beyond their T mates. Thus the number of forbidden phases is at most

    2c_0+c_1+4(c_a+c_T)−2C+(m+2c_D)
      ≤ 4k−m+2,

using C≥m−1. In winding-four saturation k=4, one may equivalently count its four T edges at eight marks, the unmatched a at two, and its four D edges at four, for a total of at most fourteen. The general count explicitly also covers selected positive 1 and negative 0 when present.

## Contraction at an unmarked phase

Choose an integer representative r of an unmarked phase. On surviving row and column indices put

    f_R(j)=j−floor((j−r−1)/a),    f_C(j)=j−floor((j−r−2)/a).

Map R(i,j) to the new row R'(i,f_R(j)) and C(i,j) to C'(i,f_C(j)). Each index map is strictly increasing on its own surviving indices, and f(j+a)=f(j)+(a−1). Hence it induces an injection on the appropriate row or column quotient with new deck (1,−(a−1)). Explicitly, if two new vertices of one kind differ by k times the new deck, translate one old representative by k times its old deck to put their first coordinates and compressed second coordinates equal, then use injectivity on surviving indices.

For a surviving row-to-column edge the new vertical difference is

    f_C(j+d)−f_R(j)
      = d+floor((j−r−1)/a)−floor((j+d−r−2)/a).

For d=1 it is always d. For d=0 it can differ only when j≡r+1 (that column would be deleted); for d=2 it can differ only when j≡r (the row would be deleted). Thus each exceptional edge's marks keep both endpoints and the increment, and every ordinary edge with both endpoints surviving keeps its increment. The horizontal index increment is unchanged, so retained offsets become the corresponding offsets of the gap-(a−1) menu.

Each selected deleted row R(i,r) has an ordinary +0 outgoing and −1 incoming edge. Each selected deleted column C(i,r+1) has an ordinary +0 incoming and −1 outgoing edge. The selected deleted rows and columns therefore correspond exactly in disjoint fragments

    R(i,r+1) → C(i,r+1) → R(i,r) → C(i,r).

Replace each such fragment by the single directed +0 edge from R'(i,f_R(r+1)) to C'(i,f_C(r)), whose compressed indices agree. One can use any translates r+na in this displayed rule. Different fragments have distinct surviving endpoints of each kind (their phase assignments distinguish them from deleted vertices). This contracts paths inside the same simple directed cycle and preserves both role uniqueness and one connected component.

There are exactly m fragments. To see this, lift the original oriented circle and count signed crossings of the integer-index cut r+1/2 modulo a. For each directed edge the signed count is the change in floor((j−r−1/2)/a) between its endpoint indices. The total telescopes to −m because the lift changes by −am vertically. An exceptional edge cannot cross this cut: a D or positive 1 would start at j=r, and a T would start at j=r or r−1, every such case marking r; a and negative 0 have vertical increment zero. Ordinary +0 does not cross. The only crossing arcs are therefore the downward negative-1 arcs from the deleted column to the deleted row, one per fragment. This gives exactly m deleted rows and columns. The replacements remove m positive-0 and m negative-1 uses; every other role survives in its corresponding new offset. The new profile is ((a−1)m,−am,0,m,0) with the same canceled counts, proving the contraction.

## Finite base and the winding-four statement

At m=4 the paired-crossing count gives k≥4. If k=4 is realized at a>14, repeat the hand contraction until a=14, keeping its four canceled pairs. In the remaining cases a=2,...,14, the preceding even-saturation hand theorem ([the final even-saturation proof](https://github.com/Sodelin/Research-Commons/blob/1bc0685494b4ad2e9db8f6f23436a3cbbe60127d/research/2026-12-10-proofbridge-unrestricted-radial-even-windings-and-6555/even-saturation.md)) forces one ++, one −− and one down crossing, no up, with just the unmatched negative a and positive T. The two canceling pairs at each of a and T fix all the plus and minus counts.

The exact standalone small-base replay records the ordinary sweep frontier (each column role and each live partner), the remaining counts of each sign and offset, and a five-bit register for the three required crossings and two unmatched kinds. In increasing physical row order, the previous integer row's T and current row's a cross if both are present; if just one is present it records the corresponding unmatched kind. A skipped row has neither. Processing an empty row after the final selected row accounts for its pending T. This register enforces exactly the hand branch, not a heuristic bound. It is safe to drop a state if a live column lies below the smallest remaining offset of its missing role, or if more live roles remain than two per remaining row. Translation removes leading skips, and no nonempty open component can have all its ports closed before terminal. No base case completes; the largest replay has 842,316 visits. Hence k≥5 universally at m=4.

For a≥5, take the established winding-three witness ([the explicit winding-three witness](https://github.com/Sodelin/Research-Commons/blob/3a232cf4c52e8d824a2ffc9f2b2a800249210d9d/research/2026-12-10-proofbridge-generic-moment-thresholds-and-five-offset-cycles/five-offset-winding-three.md)), with b=1. Its first cyclic stretch is 0,−a,−a−1,...,−2a+1; its minimum row −2a+1 has row pair (D,1), and its next smallest −2a+2 has (0,1). Indeed the later run endpoints are −a+1,2,a+2,5,a+4,a+3,2a+3,a+6,4,4−a,2−a,1,0 and intervening runs are monotone. In increasing physical row order these are therefore the first two rows, giving the open column path D→1→2, or relative path a−1→0 after the two-row advance. The established unit return W at that frontier (proofbridge-2026-12-10-1645-general-five-offset-upper-README.md) supplies one winding at cost a+3=D+2. The length becomes 3D+3+D+2=4D+5 exactly. This proves the sharp claim a≥5.

## Verification scope

The universal phase contraction is a hand argument. The finite saturation base uses the package-free Node integer replay, with no LP/SMT, floating tolerance, full large-gap sweep, or Lean-kernel claim. Native Node v24.22.3 ran the small base in 3.839 seconds, exit zero. The companion contraction checker independently performed 2,496 actual row-and-column contractions and verified 137,683 local phase comparisons, exit zero. Those examples are not used as the universal proof.
