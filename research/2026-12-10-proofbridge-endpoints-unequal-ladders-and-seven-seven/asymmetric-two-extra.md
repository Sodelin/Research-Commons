# Two extra pairs for the asymmetric triple 0,1,3

## Results

Normalize to an integer menu S containing 0,1,3 and put R=max |t−1|≥2. The signed profile is (2m,−3m,m) at 0,1,3 and zero elsewhere. As usual N counts selected rows, half the edge length; k=N−3m counts matched cancellation pairs.

* **Uniform band.** For every R≥4, let F=floor((2R−1)/3). Then the exact minimum is N=3m+2 throughout F<m≤2F−1, regardless of which extreme sign is available. The construction uses the same extreme twice and works without any internal added offsets. Together with the sharp one-extra test, this determines the minimum for every m≤2F−1.
* **Full frontier for R=4,5,6,7.** No k=2 realization has m>2F−1, for any sub-menu at these radii. This exclusion is a bounded exact enumeration with effective all-m cutoffs; it is not claimed uniformly at R≥8.
* **R=3.** Beyond the primitive, k=1 is impossible. At m=2 the minimum is 8 exactly if −1 is allowed, or if −2 is allowed together with at least one of 2 and 4. Otherwise k≤2 is impossible. For m≥3 there is no k≤2 realization. These last claims come from exact fixed-m enumeration and an all-m cutoff.
* **R=2, all lengths.** If −1 is allowed, N=5m−2 for all m≥1 (the extra offset 2 is not needed). If −1 is absent, no single cycle exists for m≥2 at any length. At m=1 always N=3.

The one-extra dependency is the exact preceding asymmetric theorem with b=2: k=1 at m≥2 iff R≥floor(3m/2)+1, equivalently m≤F. Its sign-floor argument excludes k=0 at m≥2. For R=2,3, F=1. Outside the stated exact or no-cycle regimes, an excluded k≤2 need not imply absence at larger k.

## Ordinary paths

Write U for an ordinary row move +2 with pair (3,1), and D for a move −1 with pair (0,1). An ordinary up path of u up moves is specified by the u+1 down-run sizes d_0,…,d_u surrounding or separating the up moves. If each d_i is 0 or 1 and adjacent sizes never both equal 1, its successive down runs occupy disjoint integer intervals in increasing spatial order. In fact the next run starts 2−d_i higher than the current top, and its bottom exceeds the current top by 2−d_i−d_{i+1}≥1. If the starting layer is x, its row hull is [x−d_0,x+2u−Σd_i+d_u]. This also applies to a singleton when u=d_0=0. We will use the actual row sets of such paths, not require their hulls to be filled.

A pair (a,b) on a row transition means plus offset a at its source and minus b at its destination, thus step a−b. On all our witnesses the only nonordinary minus transitions have offset t, and shift the corresponding negative column from its default row layer y to y+(t−1) after subtracting the normalized middle offset 1 from columns. Distinct such columns, together with distinct rows and closure of the row traversal, establish one simple alternating cycle.

## Positive extreme construction

Suppose t=R+1 is allowed and F<m≤2F−1. For O1 take u=m−F ups, with d_i=1 for odd i and 0 otherwise, including d_0=0. Let its net rise be P=floor(3u/2) and let ε=d_u; then P+ε=ceil(3u/2)≤R−2. For O2 take F ups, with d_i=1 for even i<F and 0 otherwise, in particular d_F=0. This gives net rise Q=floor(3F/2)≤R−1, initial bottom extension 1, final top extension 0. Also Q≥3.

Start at row 0 and use these four blocks, each exceptional pair followed by the indicated ordinary path:
```
(t,1) O1;   (t,1) D^P;   (0,t) D^(Q−2);   (0,t) O2.
```
Their respective reached row hulls, each including the destination of its exceptional pair, are
```
[R,R+P+ε], [2R,2R+P], [R−Q+1,R−1], [−Q−1,0].
```
The last block ends at 0; the four hulls are pairwise disjoint, since R+P+ε≤2R−2 and R−Q+1≥2. The exceptional minus destinations R−1 and −Q replace their columns by 2R−1 and R−Q, respectively, in separate gaps. Thus no row or column collides. There are m normal ups and 2m−2 normal downs, since total ordinary downs equal the down runs of O1 and O2 plus P+Q−2, which is 2(u+F)−2. The two (0,t) pairs supply the two remaining plus offsets 0. Both signs use t twice. This realizes N=3m+2.

## Negative extreme construction

Suppose instead t=1−R is available. For O1 take u=m−F−1 ups (now u≥0), with d_i=1 at odd i and 0 otherwise, including d_0=0. Its rise P=floor(3u/2) is at most R−4, and its terminal extension ε≤1. For O2 take F−1 ups, with d_i=1 at even i and 0 otherwise, including both endpoints when their parity permits. Its net rise is Q=floor(3F/2)−2≤R−3, its initial extension is 1, and its terminal extension η is 0 or 1. Here Q≥1.

Start at 0 and use
```
(3,t) O1;   (3,t) D^(P+3);   (t,1) D^(Q+1);   (t,1) O2.
```
The reached row hulls are
```
[R+2,R+2+P+ε], [2R+1,2R+4+P], [R−Q,R+1], [−Q−1,η].
```
Again they are disjoint and the last endpoint is 0. To see the gaps explicitly, R−Q≥3>η; the first hull starts just past the third; and R+2+P+ε≤2R−1. The two exceptional minus destinations are R+2 and 2R+4+P. Their replacement columns are 2 and R+4+P: the first lies between the last and third hulls; the second is above the first hull and at most 2R, strictly below the second. Thus no column collides. There are m−2 ordinary ups, plus two plus-3 incidences on (3,t), and 2m ordinary downs: the ordinary down runs plus P+3+Q+1 sum to 2((m−F−1)+(F−1))+4=2m. Both signs use t twice. This again realizes N=3m+2. The preceding one-extra theorem gives minimality throughout the band.

## Finite completeness of the two-extra frontier at small radius

We first cap m at k=2 independently of enumeration. For R=3,4, use the previously verified full-menu affine potential q with scale d=2(R−2), q(center)=0, and q(radius r)=2R−2−r at r>0. For these radii its bound is q·profile−dN≤2 on all cycles. Our new asymmetric profile has q·profile=2m(d+1)+md=3dm+2m, so m≤(R−2)k+1. This is a new substitution into that existing all-profile potential, not an assumption that the prior midpoint formula covers the new profile.

For R≥5 the same cutoff m≤(R−2)k+1 follows from the established compact cut lemma for long negative arcs, with no need for larger full-menu sweeps. That lemma proves J≤e+z+b_0 for the marked long junctions, where e is crossing excess, z is wholly empty layers, and b_0 is the number of plus midpoint rungs; its proof depends only on long arcs (length≥R−1≥4), matchings, and positivity of cut crossings, not the target's outer weights. Let p count all nonidentity negative path components, a_0 count nonzero short canceled arcs, L_0 count long canceled arcs, and q_0=Σ(R−r_i) over the k canceled pair radii. Then J=L_0−p_L with p_L≤p+a_0; also q_0≥2a_0+Rb_0, W−N=p+z, and k=L_0+a_0+b_0 as in that proof. For the asymmetric target, the projected length identity is now 2m+Σr_i=W−1+e while N=3m+k. The same subtraction gives
```
k(R−1)+1−m = q_0+p+z+e ≥ k,
```
using L_0≤p+a_0+e+z+b_0. This proves the cutoff. The elementary inequality Σr_i≥m+k−1 also follows immediately from the length identity and W≥N; it prunes canceled pairs without affecting completeness.

A k=2 realization uses exactly two canceled labels t_1,t_2 with multiplicity, both in [1−R,1+R]. Fix such an unordered pair. Its plus multiplicities are the target's positives, plus this pair; its minus multiplicities are 3m copies of 1, plus this pair. Translate some row to 0 and rotate the cycle so that a minus occurrence of t_1 is on the first transition (possible even when that label equals 1). Enumerate all choices of outgoing plus and next-row minus labels with the exact remaining multiplicities, deriving the next row by the transition equation. Reject immediate repeated rows or columns, and require final return to row 0. This is complete for that fixed pair, with no row-span cutoff. The checker enumerates precisely the remaining cases:
```
R=3: m=2,3
R=4: m=4,5
R=5: m=6,7
R=6: m=6,7,8,9
R=7: m=8,9,10,11.
```
The only accepted cases are at R=3,m=2, with pairs {−2,2},{−2,4},{−1,3},{−1,4}. Since 3 is part of the triple, this gives the asserted smaller support criterion. Every sub-menu is handled by intersecting the allowed canceled labels with the pair census. The checker performs a complete finite enumeration; its finding of no k=2 above the uniform band is stated only for the radii listed.

## Radius two all-length exception

At R=2 the right extreme 3 is in the triple. If −1 is absent, S lies in {0,1,2,3}. Its prior exact 12-state profile bound p_0−p_3≤1 gives m≤1 for our asymmetric profile and does not depend on k.

If −1 is present, translate offsets by +1, so the full enclosing menu is {0,1,2,3,4} and the profile is (0,2m,−3m,0,m). In the convention z=(p_0,p_3,p_4), the exact previously certified global affine lower bound q=(-3,4,5), terminal height −2 gives N≥5m−2 on this ray. Attainment is a new literal pump: in ascending row order use plus/minus pairs
```
42 12 (42 04 12 40 12)^(m−1) 12.
```
The start has rows 0,1; a block starts at row p=2+5j; the final 12 is at row s=2+5(m−1). The negative columns in each block are the five consecutive columns [p+2,p+6], between the start columns 2,3 and final column s+2. They are all distinct. The row orbit goes from row 0 through (p,p+2,p+3) for the blocks in increasing order, then through s, then through (p+4,p+1) for the blocks in decreasing order, then 1→0. Direct substitution of row+label verifies each column match, so the positive columns are the very same distinct columns. The start and end seed, and each block, separately add profile (0,2,−3,0,1). Thus the row count 5m−2 is exact and the construction does not use translated offset 3 (optional normalized offset 2). The preceding affine bound and no-cycle invariant are prior certificates; the literal all-length asymmetric pump is proved here.

The companion replay checks the displayed finite exclusions, both universal-band parametrizations on a wider finite rectangle, and direct radius-two pumps. The all-R band and radius-two pumping are hand proofs; the bounded census is executable exact arithmetic; no full Lean geometry claim is made.
