# Strict lattice midpoint surplus lower bound: each canceled offset pays its radius minus one

Nolan Downard and Dot, December 10, 2026. This is a hand bound sharpening the [published one-extra-row alternative](https://github.com/Sodelin/Research-Commons/blob/842e145cb1dcfc0134db433a6a050cb2529edcfb/research/2026-12-10-proofbridge-six-seven-endpoints-and-midpoint-cycles/cycles/README.md). It does not claim the resulting lower bound is the exact minimum for all m or menus.

Take any finite integer offset menu contained in u+gℤ and containing u,u+g,u+2g, with integer g>0. Suppose one simple alternating row/column cycle realizes the midpoint profile (m,−2m,m) at those three offsets, zero at all others, with m≥2. Let N=2m+k be its row count. Pair k canceled plus/minus occurrences by identical offset, retaining only the signed profile after deletion. For each canceled pair let d_i be the absolute normalized distance of its offset from the midpoint. Let R be the largest normalized offset distance of the menu. Then
[
m \le \sum_{i=1}^k \max(d_i-1,0) \le (R-1)k.
]
Thus for R>1 any realization needs at least 2m+ceil(m/(R−1)) rows. For R=1 (exactly the midpoint triple) there is no realization at any cost at m≥2. The coefficient R−1 cannot be reduced uniformly in m,k for every R≥3: the previously published ladder attains k=1,m=R−1 on any lattice menu with that radius. That does not establish attainable equality at larger k. For R=2 a concrete equality example follows after the proof.

## Cut bound

Subtract the midpoint offset from the column positions. In a connected cycle all row and centered column positions lie on one residue class modulo g. Rescale to integer layers, with at most a row vertex and a column vertex at each layer. A midpoint edge is vertical, short edges have length one, and long edges have normalized length d≥2. Write W for the number of integer layers between the extreme layers inclusively, V_0 for the midpoint edge count, and H=Σ_i max(d_i−1,0). Every cut between successive layers strictly between those extremes has positive even crossing count (each traversal across the cut must be paired with a traversal back), hence at least two. Summing crossings gives total edge length at least 2(W−1). Since the simple cycle has 2N distinct vertices, 2N≤2W. All long offsets have zero prescribed signed profile, with equal plus and minus occurrences, so their total length in excess of one per long edge is 2H. Summing lengths exactly therefore gives
[
2m \le V_0 \le 2+2H.
]
The left inequality holds because the signed count of midpoint edges is −2m.

## The equality in the weak bound is impossible

Assume m=1+H. Equality must hold throughout the cut argument. Both vertices of each layer between the extremes must occur, every interior cut has exactly two crossings, and all midpoint edges are negative. In particular H>0 and some long offset occurs, hence a negative long edge occurs. Orient the cycle from row to column on positive edges and column to row on negative edges; the two crossings of each cut travel in opposite directions.

If any edge skips an interior layer j, it crosses both adjacent cuts. On each adjacent cut there is exactly one other crossing edge. These other edges must be different and meet layer j: if one also skipped j it would be the sole other edge on both cuts, and the two vertices at j would be left with at most their single internal edge, impossible. With two external edges and two occupied vertices at j, they must meet different vertices and join via the vertical edge; a same-vertex attachment would leave the other vertex with degree at most one. The vertical edge is negative, so those two external edges are positive.

Now take the negative long edge's lower layer a and let e be the other edge crossing the cut (a,a+1). Layer a+1 is skipped by the negative long edge, so e is positive and meets a+1 by the preceding rule. If its lower layer were less than a, e would skip a and that same rule would force the negative long edge incident at a to be positive, contradiction. Thus e also meets layer a.

Opposite crossing orientations then make e and the negative long edge share exactly the same row or column vertex at layer a: when the negative long edge travels left it arrives at the row vertex, and e, traveling right, leaves that row vertex; when it travels right it leaves the column vertex, and e, traveling left, arrives at that column vertex. That common vertex already has degree two. The other occupied vertex in layer a cannot take a vertical edge or a right-crossing edge, so it needs two edges crossing the left cut. If a is the extreme bottom layer there is no such edge. Otherwise those use all the left-cut crossings; the set of all used vertices strictly left of a together with the other vertex of a has no cycle edge leaving it, a nonempty proper component. This contradicts the single cycle. Hence m≠1+H, and integrality gives m≤H.

## Sample equality at R=2

Use uncentered offsets (−1,0,1,2,3), midpoint 1, m=k=2. The triples (row, plus offset, minus offset at the destination row) in traversal order are
[
(0,-1,1), (-2,0,1), (-3,3,-1), (1,2,1), (2,0,3), (-1,2,1).
]
The next row is row+plus−minus. The six source rows are distinct and the six traversed columns are −1,−2,0,3,2,1, all distinct. The plus profile minus the minus profile is (0,2,−4,2,0), so N=6 and the proved bound is exact on this instance. This is a direct certificate, not a claim for arbitrary m at radius two.

**Optional signed-count refinement.** If c₀ of the canceled pairs use the midpoint itself, then V₀=2m+2c₀. The cut counting consequently gives the additional bound m≤1+H−c₀. Combine it with m≤H by taking the smaller right-hand side. The strict saturation argument above uses absence of positive midpoint edges; it does not imply strictness of 1+H−c₀ when c₀>0.
