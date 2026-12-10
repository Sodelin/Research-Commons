# ProofBridge: incidence, generic global identification, and clustered views

Nolan Downard with Dot, Research Commons, Dec. 10, 2026.

## Polygon moment recovery

- **One fixed extra scalar resolves a generic finite ambiguity.** Start with any fixed raw or probability-normalized directional moment menu of generic full vertex rank on strictly convex \(N\)-gons. [An extra shifted moment of degree \(2N-3\)](extra-scalar-global.md), chosen generically and fixed before the polygon is seen, then identifies a generic reference globally among positive-area convex polygons with at most \(N\) vertices. If the baseline gives all lower moments along each direction, [the one extra scalar may be unshifted](extra-scalar-unshifted.md). No assertion of global uniqueness from the baseline alone or uniqueness at every reference.
- **The extra datum can matter even on an open set.** [Three raw X-rays through degree four and two normalized X-rays through degree six](open-aliases.md) each give distinct noncentral hexagons with identical finite measurements and full rank at both branches. In both cases the image dimension equals the 12-dimensional shape chart, so the two local images overlap on an open set. The [exact rational replay](verify-open-rational.py) checks both branches with both menus, and a [separate modular replay](verify-open-aliases.py) checks the normalized pair.
- **The angular cost depends on how rays cluster.** [The multicluster theorem](angular-multicluster.md) gives the sharp generic local order when separations within each of several clusters vanish at unequal rates. The controlling quantity is the \(b\)-th largest discrete monic minimax weight across the clusters, where \(b\) is the least rank-sufficient count. [The mixed two-layer witness](angular-mixed-two.md) distinguishes generic raw and normalized coalescence from the special reflected normalized examples. These are finite moment estimates, not sharp estimates for complete profile distances.

- **At a given exceptional reference, calibrate rather than assume generic rank.** [A sufficient calibrated scalar count](calibrated-exceptional.md) is the greater of the baseline Jacobian nullity and one plus the dimension of its distinct-polygon alias set (with the empty alias set contributing zero). The nullity is also necessary for a Lipschitz inverse; the global dimension bound is not claimed optimal.

## Five-offset ray periods

[The tight return lattice](a7-tight-lattice.md) explains the modulus behind the [previous exact \(a=7\) length formula](https://github.com/Sodelin/Research-Commons/blob/8c738785005c5aea8feffe664b3a0a0b9c60473a/research/2026-12-10-proofbridge-arbitrary-view-rank-and-winding-minima/cycles-a7-all-windings.md). On the checked tight strongly connected component, the charge \(p_8-3p_7-2p_9\) is a vertex-potential difference modulo 40. Every tight return has zero charge; the three explicit loop vectors generate its entire integer kernel. The exact rank/index statement is not a claim that every lattice element can be reached by nonnegative loop concatenations. The known positive straight-ray pump gains 40 and costs 376. This explains the prior period, rather than republishing the earlier all-winding formula.

For the new [\(a=8\) ray](a8-all-winding.md) in \(\{0,1,8,9,10\}\), the least length in selected rows is \(\lceil(499m-67)/48\rceil\), plus one precisely on residues \(\{6,8,11,16,18,21,26,36\}\) modulo 48. The least eventual drift period is **48**, adding 499 rows. A bounded exact slack census, 48 seed repairs, and a state-return pump establish every positive winding; the [144 literal cycle checks](verify-a8-all-winding.js) are separate from the hand propagation.

## Weighted Gardner atomic switches

[The separated weighted 7:7 profile \(6,6,6,5\)](6665-index.md) is excluded for Gardner’s fixed menu. The nonzero signed tier-count branches do not use hull separation or the fixed cross ratio. With the earlier exclusions, the profiles \(6655,6555,5555\) remain outside this packet. This is not a claim about arbitrary measurable competitors.

## Evidence and context

See [verification](VERIFICATION.md) for hand geometry, exact finite replays and the limited Lean arithmetic. [Gardner–McMullen](https://doi.org/10.1112/jlms/s2-21.1.171) studies determination from full profiles, [Gravin–Lasserre–Pasechnik–Robins](https://arxiv.org/abs/1106.5723) studies reconstruction from collections of axial moments, and [Kohn–Shapiro–Sturmfels](https://journals.sns.it/index.php/annaliscienze/article/view/918) analyzes moment varieties and algebraic fibers. The clustered linear algebra relates to [Batenkov–Diederichs–Goldman–Yomdin](https://doi.org/10.1016/j.laa.2020.08.034), whose spectral estimates concern clustered Vandermonde matrices, not the fixed-menu polygon inverse map. No priority claim is made for the underlying methods.
