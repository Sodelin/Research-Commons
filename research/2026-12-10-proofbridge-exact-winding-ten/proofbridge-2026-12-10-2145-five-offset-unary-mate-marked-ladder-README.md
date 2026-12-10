# Rigid marked ladders and unary companion exclusion for winding-eight k10

These are exact local projection refinements for the remaining seven- and eight-crossing tree branches of winding-eight excess ten. They tighten the earlier two-++ / one-unmatched-negative-a chart (proofbridge-2026-12-10-2130-five-offset-essential-two-PP-one-MA-chart.md, SHA d624a9ea9ee06bc1b1c8be36a1c00300054e7f642c073504e2e9335c3372162d). No global existence or impossibility is asserted by this note alone.

## Companion occupancy is a unary constraint

At any crossing with T-row anchor g, put R₀=g, R₁=g+1, C₀=g+D, C₁=g+T, with D=a+1,T=a+2. The two smoothed arms belong to distinct constituents (in particular in the incidence trees used here). Therefore a shape owning one arm may not occupy **any vertex of the other arm**. This is a local shape condition once its own tagged anchor is fixed; it does not require another constituent shape to have been chosen.

For either ++ or −−, the row-lower arm owns R₀,C₀ and the row-upper arm owns R₁,C₁. They forbid the other row/column pair respectively. The minus case reverses directed traversal and swaps which row-arm is higher in essential nesting, but the forbidden physical endpoints do not change. For either mixed crossing, RR forbids C₀,C₁ and CC forbids R₀,R₁. In an integer z-mask using z(R(r))=2r and z(C(c))=2c−1, the solver adds these two companion bits to the cumulative forbidden mask as soon as it places a tagged atom. Any previously or subsequently occupied forbidden bit kills the partial shape. Bits outside its global excursion range need not be stored. This only discards shapes impossible for every actual neighbor.

## An exact O(a) chart and its adjacent ladder

Take a positive essential constituent with one original unmatched −a, exactly two ++ ports, one row-upper left port and one row-lower right port, and no other marks/crossing/plus-D incidence. The prior exact local chart says its cyclic row word is
$$
(+a),\quad (-1)^i,\quad (+a),\quad (-1)^j,\quad (-a),\quad (-1)^k,
\qquad i\ge0, j\ge1, k\ge2, i+j+k=a.
$$
Normalize its first +a source to row 0. The second begins at s=a−i. The rows are [0,k], [s,a] and [a+k,a+s]. If the first +a is the lower ++ port, row 1 already belongs to this constituent, but is the upper mate's row, impossible. If the second +a is that port and i>0, row s+1 is already in [s,a] and is the upper mate, likewise impossible. Thus the right lower port is the second +a and i=0. This leaves exactly a−2 chart shapes, 2≤k≤a−1 (none at a=2). The upper left anchor is −1, the lower right anchor is a, the only unmatched a anchor is k−1, and the actual occupied rows and columns are
$$
R_k=[0,k]\cup\{a\}\cup[a+k,2a],\qquad
C_k=[1,k]\cup[a+k,2a]\cup\{a+1,2a+1\}.
$$
Both own-port companion prohibitions also hold on these exact sets. Translation to the source of either tagged port gives the same normalized chart used by the general enumerator. The chart is therefore exact **after** unary companion bans, not a heuristic replacement. The optional regression compares its entire output with the general enumerator with those bans at a=3,8,17,32 for both origin choices; all eight exact list comparisons agree.

Consider consecutive such constituents, lower one with k and higher one with k', sharing the lower's right ++ to the higher's left ++. Translate the lower by −a and higher by 1 to normalize the common T-row anchor to 0. The lower's positive row interval [k,a] must avoid the higher's initial row interval [1,k'+1]. Avoidance is equivalent to k≥k'+2. This single inequality also suffices for disjointness of the two complete translated row/column masks: the other row pieces are negative or begin at a+1 on the higher side, and the only potentially overlapping positive column pieces are [k,a] and [2,k'+1]. The remaining tagged anchors and marks do not conflict (lower unmatched a anchor negative, higher positive; no unmatched T). Thus this adjacent **occupancy-and-anchor projection** between two such chart vertices holds exactly when k decreases by at least two. A run of t consecutive vertices of this type therefore needs a≥2t+1. This is a local neighbor projection, not a claim that an arbitrary collection of such matches defines a globally connected witness.
