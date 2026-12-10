# Exact all-winding law for five offsets {0,1,10,11,12}

For every positive integer m, let N(m) be the minimum row count in a simple connected alternating bipartite cycle on offsets {0,1,10,11,12} with signed profile (10m,−11m,0,m,0) in that order. Then

    N(m)=ceil((593m−65)/48) + 1_{m mod 48 in {6,9,12,14,15,20,26,29,32,40,46}}.

Here a signed coordinate is the count of positive uses minus negative uses; individual edge count is twice the row count. In particular the least eventual constant-drift step is 48 with row drift 593, and there is no initial transient. This claim concerns only the stated ray.

## Anchor and finite sweep

Use the exact 13-slot frontier from the previously checked a10 lower certificate ([`a10-forward-scan.js`](a10-forward-scan.js), SHA-256 05f411fcdda0b524bf3f816efe455ffa45e1178ec0981a8260d2c459a033da0e). Its forward sweep remembers the current and next 12 columns: each slot is unused, complete (both signs filled), or live (one sign filled) and paired to the other open endpoint of its partial path. The chosen offsets for a row must be distinct with free roles, and the last path may close only at the terminal state. A shift is possible only when the oldest column is not live. The initial state is empty. These are exactly the roles and single-component constraints for a simple alternating cycle. In the packed graph the latest slot is always empty, so the other twelve fit in two exact 30-bit integers, and a hash match compares both halves.

The prior replay regenerated all 25,432,642 states and 91,386,669 edges. Its integer potential is anchored at h(initial)=0 and h(terminal)=65 for reduced slack h(v)−h(u)−weight, using row weight q_plus−q_minus−48 with q=(0,0,518,593,631), and skip weight zero. The all-m replay regenerates the same fixed point from the empty state with integer range checks. When the worklist empties, each discovered state has been processed after its last increase: any newly created state is enqueued because its proposed height exceeds the initial sentinel, and all of its outgoing states are discovered. Consequently all reachable edges obey the inequality and the fixed point gives the same nonnegative edge slacks; the earlier independent full edge scan can also be repeated by setting CHECK_EDGES=1.

An accepted word on the desired ray has total slack 48N−593m+65. Its signed coordinates A=p_10,D=p_11,T=p_12 have A=T=0, so it also has parity A+T≡0 modulo 2.

## Inverse sweep and the exact slack test

Rather than storing 91 million reversed arcs, the replay generates the exact predecessors of a state on demand. For a nonterminal state first unshift its slots by one, restoring all live partner indices. Its dropped post-row slot 0 was either unused or complete, so test both. A skipped-row predecessor needs no further change. In a selected-row inverse, positive offset A0 must be post-row complete or live plus and negative offset B0 post-row complete or live minus. A live plus chosen slot was unused before this row and is itself the surviving plus endpoint X; otherwise the complete chosen slot was previously live minus with partner X. Mirror these two cases for the negative choice and surviving minus endpoint Y. Enumerate post-row live pairs (X,Y) consistent with the constraints, then undo the row by clearing previously unused selected slots and reconnecting previously used ones to their old partners with the old signs. Discard unrepresentable predecessors or any packed key not in the exact reachable-state table. A terminal predecessor has exactly the two chosen slots live (negative at A0 and positive at B0), paired to each other; all other slots were unused or complete, so enumerate their two-valued statuses. Each forward transition has this inverse, and every nominated reachable predecessor reconstructs that forward transition. The [calibration runner](a10-inverse-calibration.js) cross-compares this predecessor method against all 507,341 labeled forward arcs of the smaller calibration graph.

All edge slacks are nonnegative integers. First compute exact unconstrained reverse distances to the terminal up to slack 72; no path of total slack ≤72 can use a vertex whose reverse minimum is larger. In the trimmed graph close the reverse layers of **exact** accumulated slack from the terminal, also recording additive parity A+T. Saturate the zero-slack edges of a layer before progressing to higher layers. The resulting table says whether there is an accepted word of a given exact slack and parity, allowing any signed profile. Hence for a given m the smallest present parity-zero slack satisfying 593m−65+slack≡0 modulo 48 is a necessary lower bound. The full table of these smallest slacks, indexed by m=1,2,...,48, is

    [0,31,14,45,28,59,42,25,56,39,22,53,36,67,50,33,
     16,47,30,61,44,27,10,41,24,55,38,21,52,35,18,49,
     32,15,46,29,12,43,26,57,40,23,6,37,20,51,34,17].

All entries are at most 67, so a search cap of 72 suffices. The suffix core contains 44,884 frontier states and 1,054,589 reached (state,slack,parity) triples. The separate prefix closure is run in reverse from state 4, yielding 44,738 states and 1,054,425 reached triples. It may lower its cap by the minimum suffix cost from state 4, since a feasible combined word must pay at least that cost. No signed-profile feasibility is assumed in obtaining these lower bounds.

## Repair and pump

State 4 is the frontier with just one open path from relative column 9 to column 0. Three open return words U,V,Z at this state have signed projections (A,D,T;cost)

    U=(−9,23,−7;95), V=(−1,1,3;41), Z=(1,1,−1;10).

The standalone replay verifies the literal return paths, selected-row counts and zero net reduced slack. For each m=1,...,48, split a minimum-slack word through state 4, choosing prefix and suffix of matching parity from the reverse tables. If their combined signed projection is (A,D,T), insert x copies of U, y copies of V and z copies of Z with

    x=(m−D+2A+T)/48,  y=8x−(A+T)/2,  z=17x−(3A+T)/2.

These solve for projection (0,m,0). The replay finds a split with nonnegative integral exponents for each of the 48 first positive representatives, and checks each resulting word physically: actual edges' distinct sign roles, the full signed profile, selected-row count, and exactly one closed component.

The verified open return U V^8 Z^17 has full signed gain (480,−528,0,48,0), costs 593, and restores the same frontier. Arbitrary repetitions at the repair point thus give the upper bound at all later representatives, with the same minimum slack. The source physically verifies two pumped rounds in addition to the first representatives (144 full witnesses total). The integer quotient and the exact slack table give the asserted simple round-up correction. The +48/+593 law follows starting at m=1. Conversely any eventual constant drift in step P must have integer row gain 593P/48, by iteration and the limiting slope. Since gcd(593,48)=1, 48 divides P, proving least eventual step.

## Replay boundary

Run `node --expose-gc --max-old-space-size=450 a10-verify.js`. No external inputs, packages, or solver are used. This is exact integer computational verification plus the sweep, inverse and pumping arguments, not a full Lean verification. Finite matches on the calibration menu are an independent check of the inverse implementation, not a premise replacing the inverse argument above.
