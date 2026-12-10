# Uniform three-sixteenths excess slope via backward negative-T demand matching

For any integers a≥2 and m≥2, put D=a+1 and T=a+2. On the adjacent offsets {0,1,a,D,T}, a simple connected alternating bipartite cycle with signed profile (am,−Dm,0,m,0) and selected row count N satisfies
$$
N\ge(a+2)m-1+\left\lceil\frac{3(m-1)}{16}\right\rceil .
$$
In particular the asymptotic lower slope increases to a+2+3/16. This is a hand lower bound, not a sharpness, exact minimum or full Lean claim. The new argument matches ++ interfaces to individual strong incidences by a backwards closure of negative-T demands, and charges ++/up together rather than allowing them to spend the same crossing budget independently.

## Notation and supplied facts

Use the annular crossing/smoothing geometry and weak/strong mark definitions in proofbridge-2026-12-10-2045-five-offset-uniform-slope-one-sixth.md, SHA-256 45233b7b873d8e6fb6409053d1b9fab19a1278ff5d9e9c974004cd30a1ecfb13. There are C crossing links, z contractible components (disks), ℓ negative essentials, and incidence graph H of rank g. Let k=N−Dm, x=k−C, y=C−m+1=g+z+2ℓ, s_a=c_a−C/2, s_T=c_T−C/2. Let τ and t_− count positive and negative unmatched T, so τ+t_−=2s_T. Set e=c₀+c₁+c_D=x−s_a−s_T and
$$
X=e+2s_a=x+s_a-s_T,qquad J=X+t_-.
$$
Thus J counts all individual strong original incidences on the entire drawing (ordinary anomalous incidences, unmatched a of both signs, and unmatched negative T), but it does not count a constituent marked strong merely by its nonpositive annular degree. Weak vertices are positive essentials with positive unmatched T incidences and no strong mark. Matched crossing arcs are not marks.

As proved in the one-sixth note, H has no loops. Essential-to-essential links only join consecutive essentials in nesting order, and disk links lie within one band of the essentials with at most its two bounding essentials. Also, a link cannot directly join two essentials of opposite degree signs. Indeed its local corridor runs between same-direction smoothed arms, so lies to the left of one and the right of the other. If the two nesting essentials had opposite orientations, the complementary sides facing one another would instead be both left or both right. This contradicts the side of the same corridor at its two ends.

We use three local facts proved in the one-sixth note. An upper −− source with no mixed/lower −− ports and only positive T marks or no marks cannot occur. An up whose full parallel class has size one is called good; both its endpoints must be marked, by local original support, or by being the ordinary null triangle disk. In particular a good-up essential must actually have one of the local eligible original supports −a, −0, +T, +1. At an unmarked positive essential with only an upper ++ port, or with one left ++ and one right down, its rows form a rigid interval [q,q+a] beginning at the upper ++ row q. At the lower partner of this ++, all continuations except unmatched −T and an exact two-edge ±D disk are impossible. The one-sixth note proved this while excluding collisions both with ordinary and mixed continuations. The exact same lower-partner argument applies whenever the upper row interval [q,q+a] is known and its upper ++ row is q.

We also use the first, histogram-sensitive inequality from that note:
$$
C/2\le x+s_a+2s_T+3(z+g)+\ell
     \le 3x-s_a+3(z+g)+\ell .\tag{1}
$$

## Backward demand injection for regular upper ++ interfaces

An **essential base link** is a singleton-class link between two positive essentials. Call a ++ on such an interface *certifiable* if its higher endpoint v touches no disk and no essential parallel class. Its lower endpoint can have other links. At the higher v itself there is at most one possible port on each side in essential nesting; one is this left ++, in its upper-row form. If v has a strong original incidence, record it as a potential mark for this interface (all such possibilities are kept). Otherwise v has no marks or only positive T marks.
* With no right port, horizontal degree one forces zero positive T and exactly this one plus D. It is the exterior rigid interval.
* A right ++ would give at least two plus Ds and no horizontal negative, impossible.
* A right −− would make v an upper −− source with no mixed/lower −− port, impossible.
* A right up would be good, so requires a positive T mark at v; that mark and the left plus D already exceed horizontal degree one, impossible.
* The remaining right port is a down, in its RR form at this lower endpoint. Its horizontal displacement is zero, so again there is no positive T mark; v is the rigid unmarked interval.
In either feasible unmarked/weak case the certifiable ++ requires −T at its lower partner, which is essential and so cannot be the two-edge disk.

Initially designate these interfaces as *demands*. Each demand uses the −T immediately following the lower plus-D of its own ++; these required edges are distinct across interfaces by unique incoming incidence at each column. For a not-yet-demand interface with higher vertex v strong, there is at most one possible demand supplied by an original −T at v: the right-hand ++ in which v is the lower endpoint. If all strong-incidence choices at v have already been reserved by a demand, v therefore has exactly one strong original incidence, namely this particular −T. Now v has both left and right ++ ports and no other link. Its row edges use exactly these two plus-D arcs and the reserved negative T, with no further long arc (the horizontal degree-one balance rules out any additional unmarked plus D or weak +T). The reserved −T follows the right plus-D; that row-to-row step is −1 since D−T=−1. The left plus-D is followed by −1, giving its only +a step; all remaining row steps are −1. Thus its rows are again the interval [q,q+a] starting at the left upper ++ row q. Its left interface, already certifiable by construction, consequently also demands a distinct unmatched −T from its essential lower partner.

Repeat this backward enlargement finitely, since each step adds a previously non-demand interface. All final demands have distinct reserved −T. Every remaining certifiable interface has a strong original incidence at its higher vertex not reserved by any demand, choose one. These chosen incidences are distinct across the remaining interfaces because each such vertex is higher in at most one essential base link. This injects all certifiable ++ links into the J original strong incidences. This argument does not require the whole crossing graph to be a path; it uses only the exact two slots at the regular target vertices.

## Essential singleton ups and their one half-charge

Consider only good ups whose two endpoints are essential, and let R count weak vertices with two such ups. The essential-only good-up degree of any vertex is at most two by nesting and singleton classes. Each vertex counted by R must touch a disk. Otherwise its two good essential ups occupy both adjacent interfaces, leaving it no other ports. They give RR and CC, one on each side of the positive essential. Horizontal degree one then forces exactly one +T mark and no +D, and this sole mark must support both good ups. If the mark goes from row w to column w+T, the RR is from w−1 to w, and the CC is from column w+T to w+T+1. The RR must have ordinary predecessor −1 from column w, which would then need +0 from row w. That row is already used by the +T, and the other mixed arm cannot enter that column. Contradiction.

Count eligible strong essential vertices for this essential-only good-up graph. At most X of them can have an ordinary anomalous or unmatched a incidence, and at most ℓ can be negative essentials. Any remaining participating strong essential is positive, with a negative unmatched T but no ordinary anomaly or unmatched a. Good-up support there requires positive T as well. If η counts the positive unmatched T incidences at those remaining strong vertices, their number is at most min(t_−,η); the number of active weak vertices is at most τ−η. Their degree is at most one except for the R vertices. Hence the number u_e of good essential-to-essential ups obeys
$$
u_e\le X+\ell+\min(t_-,\eta)+(\tau-\eta+R)/2
    \le X+\ell+s_T+R/2 .
$$
For the second step, min(t_−,η)−η/2≤min(t_−,τ)/2 (use η≤τ and compare η to t_−), and τ+t_−=2s_T.

## Joint accounting of all remaining ++ and up links

Let p count ++ and u count up. We bound p+u, not the two independently.

**Negative singleton interfaces.** There are at most ℓ singleton essential-to-essential ++ links joining negative essentials: they lie on a subgraph of the linear essential order. There are no opposite-sign essential links. Good singleton ups on negative essentials have already been allowed in u_e; do not add them here.

**Parallel essential classes.** A class of multiplicity j≥2 between essentials contributes at most j ++ or up links in total, since the two types are disjoint. A positive essential higher endpoint of a base ++ can be disqualified from the injection by an essential parallel class only when it is the lower endpoint of that class: its left interface is already a singleton. Thus each such essential class disqualifies at most one base ++ via this cause. The class's total joint charge is at most j+1≤3(j−1). All the class difference cycles have disjoint edge supports.

**Disk bands.** Add the joint costs of (i) all ++ or up edges touching disks in one band, (ii) possible noncertifiable base ++ with higher vertex touched by a disk of this band, and (iii) the half-charges from R for weak endpoints that touch this band. A vertex for (ii) and a vertex for (iii) are disjoint types: the former has a left essential ++, the latter a left essential good up. Therefore the correction (ii)+(iii) is at most two in any band, and only a touched boundary essential can contribute. A positive vertex touched on both sides may be charged in both bands, which only increases the upper bound.

Let z_b≥1 be the disks in this band, q_b the number of all disk-touching links there, and g_b their rank. The graph on these disks and their actually touched boundary essentials has at most z_b+2 vertices. If nonempty, q_b≤z_b+1+g_b, and with at most one touched boundary q_b≤z_b+g_b. If z_b≥2, the joint cost is at most z_b+3+g_b≤3z_b+g_b. If z_b=1 and at most one boundary is touched, it is at most 2+g_b. With z_b=1, both boundaries touched, and correction at most one, it is at most 3+g_b. Finally, if both are touched and correction exceeds one, the higher boundary must contribute (each boundary contributes at most one). It has a direct singleton link to its left essential, either the base ++ of (ii) or the good up of (iii). Those are the two band boundaries, already connected through the one disk, so including that singleton edge adds exactly one rank to this band's subgraph. The joint cost at most 4+g_b is then at most 3 plus the augmented rank.

All disk-band subgraphs (including these extra singletons) have disjoint edge supports, and all are edge-disjoint from the essential parallel classes. In particular the sum of their ranks and the parallel difference ranks is at most g. Summing, the joint disk/class correction is at most 3z+3g. A base upper vertex disqualified by both kinds of defects may have been charged twice; that too is harmless for the upper bound. This accounts for every ++ outside the injection and every up not counted by u_e.

## Conclusion

Adding the certifiable bound J, essential singleton up count, and the remaining joint charges gives
$$
p+u\le J+X+s_T+2\ell+3(z+g).
$$
Matched positive T edges are exactly ++ and up crossings, so c_T=p+u+τ and c_T=C/2+s_T. With J=X+t_− and τ+t_−=2s_T this becomes
$$
C/2\le 2x+2s_a+3(z+g)+2\ell .
$$
Take one third of this bound and two thirds of (1). It follows that C/2≤(8/3)x+3(z+g)+(4/3)ℓ. Substituting C=m−1+y and y=z+g+2ℓ yields
$$
3(m-1)\le16x+15(z+g)+2\ell\le16(x+y).
$$
Now x+y=k−m+1 is an integer; add Dm after taking the ceiling. In the specialization C=m−1, this reads 3(m−1)≤16(k−m+1) with no disk, negative or parallel budget. No computation is used in the proof.
