# Connectivity forces a linear extra-row cost

Nolan Downard and Dot, December 10, 2026. The row/column cycle convention is the same as in the earlier five-offset calculations. This obstruction holds for whole families of menus rather than one finite sweep graph. We count selected rows N; the edge length of one alternating simple cycle is 2N.

## Two-increment rigidity

Fix any permitted triple u<v<w, put g=gcd(v-u,w-v) and D=(w-u)/g, and let p be the signed profile with entries

    p_u=(w-v)/g,  p_v=-D,  p_w=(v-u)/g,

and zero elsewhere. For one copy there is a literal D-row cycle. For any positive integer m, the minimum over **unions** of alternating cycles with profile mp is Dm. At that number of rows, every component is a D-row cycle and there are exactly m components. Consequently no simple connected cycle achieves Dm for m>1, even if the menu contains other offsets.

Indeed, if a_s and b_s are the plus and minus offsets on row s, respectively, the row permutation is f(s)=s+a_s-b_{f(s)}. At the lower row count all plus offsets must be u or w and all minus offsets must be v: at each offset the matched number of opposite signs is nonnegative, and their sum is N minus half the profile's L1 norm. Therefore the row increments are a=w-v and -b=u-v, which coincide modulo a+b. Along each residue orbit there are D phases modulo a+b. The map between adjacent phases is order-preserving: distinct ordered input rows in a phase differ by at least a+b, while the difference of their increments can decrease that distance by at most a+b, and injectivity forbids equality. The D-step return map on a phase is an increasing bijection of a finite ordered set to itself, hence the identity. Every component has exactly D rows because the phase orbit itself has period D. A realizing primitive cycle is obtained by using the D rows 0,g,...,(D-1)g with cyclic addition by a modulo a+b, assigning plus w for an upward step and plus u for a downward step and minus v everywhere. Translate copies far apart for the disconnected optimum.

## A uniform linear surplus for the extreme unit-neighbor triple

Now let the integer offset menu be any subset of [0,L] containing {0,1,L}, with L>=2. For the target profile p0=(L-1)m, p1=-Lm, pL=m (zero elsewhere), every **single** alternating simple cycle with m>=2 has

    N >= Lm + ceil(m / min(2L-2,4)).

In particular the additional cost is at least ceil(m/4) for every width L>=3. The statement is a lower bound when a connected realization exists; it does not claim that every such menu realizes every multiplier.

Let k=N-Lm. At most k destination rows of f have minus offset not equal to 1, since the count of minus offset 1 is at least Lm. Call an upward edge *normal long* when its source plus offset is L and its destination minus offset is 1; it has increment L-1. Call a downward edge *bad* when its destination minus offset is not 1. A downward edge with destination minus offset 1 necessarily has plus offset 0, so has increment -1. Write k_d for the number of bad downward edges, and k_w for the number of source-plus-L edges with a non-1 destination. These use disjoint exceptional destinations (a source-plus-L edge cannot be downward), so k_d+k_w<=k. If U is the number of normal long upward edges, then U>=m-k_w.

For integer cuts t between t and t+1, any row permutation crosses a cut equally often in each direction. At a cut crossed by a normal long upward edge, if no bad downward edge crosses, the only available downward edge is from t+1 to t. Therefore any normal long upward interval not intersecting a bad-downward interval would force every unit downward edge along its span, creating a closed L-row primitive component. This is impossible in a single cycle with N>=Lm>L. Every normal long upward interval therefore meets the union of bad-downward cut intervals.

There are two bounds for U. One bad downward edge crosses d<=L cuts, and an upward interval has L-1 cuts; at most d+L-2<=2L-2 distinct upward starting rows give overlap. Hence U<=(2L-2)k_d. Alternatively, the union of bad-downward cut intervals has size at most Lk_d with at most k_d components. Every cut covered by a normal long upward edge lies in the expansion of that union by L-2 cuts on each side, of size at most (3L-4)k_d. At every cut, the normal upward count is bounded above by 1 plus the bad-downward count, by cut balance and unit-downward uniqueness. Sum over the expanded support:

    (L-1)U <= (3L-4)k_d + Lk_d = 4(L-1)k_d.

Thus U<=min(2L-2,4)k_d. Combining m<=U+k_w and k_d+k_w<=k proves the bound.

## An exact infinite example with a larger linear gap

For the sparse menu {0,1,2,3,5} and profile (4m,-5m,0,0,m),

    N = 7m-2   for every m>=1.

Use the sparse sweep, with coordinates (p0,p3,p5). This is the ray (4,0,1), not the earlier quarter-slope ray (0,-1,1); the affine slope was already in the sparse fan, while exact attainment for every multiple is new here. The verifier independently checks the slope q=(2,0,-1) and terminal intercept -2 via a 174-state potential on all 705 transitions, so every accepted walk has N>=2p0-p5-2=7m-2. The primitive seed 51 01 01 01 01 visits state 47 after 51 01. At 47 the return 01 03 51 35 01 01 51 s adds (4,0,1) at a cost of seven rows, where s skips a row. Insert m-1 copies in the seed. This yields the claimed upper bound and exact connected excess 2m-2 over the disconnected 5m. The connected cost can therefore exceed the sign-count lower bound by an unbounded amount even at fixed width.

Run node verify.js. Replay independently checks 600 literal primitive-union geometries with varying triples, 20,887 feasible small interval/capacity configurations, every local sparse-potential inequality and 128 literal cycles on the exact ray (including their cut charges). The general lower proofs and unbounded repetition are hand arguments; the replay is not a proof by extrapolation. No Lean verification is claimed by this packet.
