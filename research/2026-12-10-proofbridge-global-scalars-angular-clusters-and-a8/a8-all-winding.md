# Full length profile on the five-offset straight ray {0,1,8,9,10}

## Exact statement

Let N(m) be the least number of rows in a simple connected alternating bipartite cycle whose allowed column-minus-row offsets are S={0,1,8,9,10} and whose signed profile in this order is (8m,−9m,0,m,0), for an integer m≥1. A signed coordinate is the positive-edge count minus the negative-edge count of that offset. Length in individual edges is 2N(m).

    N(m) = ceil((499m − 67)/48) + 1_{m mod 48 in {6,8,11,16,18,21,26,36}}.

In particular N(m+48)=N(m)+499 from m=1, and 48 is the least positive constant-drift step even allowing a transient: if step P gives an eventual constant integer difference d, iteration and the limiting slope give d=499P/48, and gcd(499,48)=1. The theorem is about the stated positive ray, not all profiles or all diameter-10 menus.

## Exact finite sweep and integer potential

Translate the smallest used row to 0. Scanning integer rows x in increasing order, keep 11 slots for columns x,...,x+10; beyond that interval prior rows cannot have reached a column, and earlier columns cannot be reached in the future. Each slot records unused, completed (one edge of each sign), or live (one edge and the sign already used). Live slots are paired according to the paths of the already scanned graph. Each nonempty partial component is a path with two live opposite-sign column endpoints: each selected row uses one edge of each sign, and each completed column also has one of each. A row either skips or uses distinct offsets A,B for its plus and minus roles. Previously used role bits cannot be reused. If the proposed columns are already paired, the row closes their path, permitted only if it is the sole component; this is the terminal state. Otherwise the two remaining endpoints are paired, releasing the internal vertices. A shift discards the first slot only if it is unused or complete. No partial closed component is retained. Conversely these constraints give exactly the accepted simple connected cycles.

The standalone replay packs each slot as 0 for unused, 1 for completed, 2+2j for a live plus slot paired to j, or 3+2j for live minus paired to j. A shift lowers every remaining partner index by one, then appends an unused slot. There are at most 10 potentially nonzero slots in any state, because stored states are immediately after shifting; the 5-bit encoding thus fits exactly in a JavaScript safe integer. Terminal has a separate sentinel. The replay regenerates 749,506 reachable states and 2,754,285 arcs.

Give a selected row weight q_A−q_B−48, where q=(0,0,423,499,538) in offset order, and a skip weight zero. The replay verifies an anchored feasible potential h on every arc, with h(initial)=0 and h(terminal)=67. Feasibility means the reduced slack h(v)−h(u)−weight is a nonnegative integer for every arc. Hence the total slack of any accepted word on the requested ray telescopes to

    48N − 499m + 67.

## Exact finite lower certificate without a modular product

An accepted word on the ray has a nonnegative integer total slack congruent to 67−499m modulo 48. For every integer 0≤s≤61, the standalone replay checks whether any accepted sweep word, of any signed profile, has total slack exactly s. The missing slacks in this interval are exactly

    1, 2, 3, 4, 5, 7, 11, 13.

For the bounded test, first compute unconstrained minimum slack from the initial state and to the terminal, truncating both computations once slack exceeds 61. Every vertex of any accepted walk with slack at most 61 must have the sum of these two distances at most 61. This leaves 7,523 sweep vertices. An exact layer closure from start and from terminal then records reachable (vertex, spent slack) pairs, saturating each zero-slack layer before later positive slacks. The replay includes all arcs that can occur on a bounded accepted path; the opposite-distance test never removes such a path. Removing the empty zero-weight skip loop cannot change reachability or weights. Forward and backward closures visit 98,819 and 97,456 pairs respectively. No prefix of any walk with total slack at most 61 can exceed the cap because edge slacks are nonnegative.

For each residue, the least nonnegative slack in its congruence class is in 0,...,47. If this member is one of the eight missing values, its successor by 48 is present (and at most 61). Thus the exhaustive absence certificate proves the claimed lower bound. Tracking all three signed coordinates in the bound is unnecessary: the denominator 48 already imposes the required slack congruence. For comparison, the [prior a7 ray](https://github.com/Sodelin/Research-Commons/blob/8c738785005c5aea8feffe664b3a0a0b9c60473a/research/2026-12-10-proofbridge-arbitrary-view-rank-and-winding-minima/cycles-a7-all-windings.md) needed an additional modulus beyond its slope denominator.

## Exact upper certificate: repair at a common state and pump

Three literal words U,V,Z in the companion source are tight (zero slack on every arc) and return from state 4 to itself. Their (p_8,p_9,p_10;number of rows) vectors are

    U=(−7,17,−5;59),   V=(−1,1,2;24),   Z=(1,1,−1;8).

For each of the 48 first positive m values, let s be the minimum congruent slack established above. Inspect splits of a slack-s path at state 4 using the exact forward and reverse tables. If prefix and suffix have combined signed projection (A,D,T), then inserting x copies of U, y copies of V and z copies of Z repairs the projection to (0,m,0) when

    x=(m−D+3A+2T)/48,   y=12x−A−T,   z=19x−2A−T.

The replay finds at least one split with all three exponents nonnegative integers for each m=1,...,48, and physically verifies each resulting full profile and length by constructing the actual row-to-column matchings and traversing their single cycle. This independently checks the witnesses, rather than merely accepting a projected walk.

Also, U V^12 Z^19 returns to state 4, costs 499 rows, and has full signed profile (384,−432,0,48,0). Arbitrarily many insertions therefore extend each seed from m to m+48k without changing its slack, completing the upper bound. The replay physically verifies the original seeds and two pumped rounds (144 full witnesses). The universal extension follows from the return state, not from these bounded example checks.

## Replay status

Run `node --max-old-space-size=700 verify-a8-all-winding.js`. The exact standalone replay used Node v24.22.3, exited zero in about 2.7 seconds, and requires no external packages or input. This is an exact finite computational certificate and a hand sweep/propagation proof; no full Lean verification is claimed.
