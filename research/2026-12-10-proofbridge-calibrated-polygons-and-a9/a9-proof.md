# Exact all-winding length on {0,1,9,10,11}; least drift period 42

Let N(m) be the least number of rows in a simple connected alternating bipartite cycle whose column-minus-row offsets belong to S={0,1,9,10,11}, and whose signed profile in this order is (9m,−10m,0,m,0), for positive integer m. Then

    N(m)=ceil((159m−19)/14) + 1_{m mod 42 in {6,8,9,12,14,15,20,23,26,29,34,40}}.

In particular N(m+42)=N(m)+477 starting at m=1, and 42 is the least possible positive drift step even with a transient. The result is exactly scoped to this ray.

## Finite graph and edge potential

Sweep rows in increasing integer order, starting with the minimum chosen row translated to 0. At row x keep the 12 slots for columns x,...,x+11. A slot is unused, complete (both edge roles used), or live (one used role), and live slots are paired by their components in the partial cycle. Each component is a path whose two live endpoints have opposite roles, because every used row and every complete column has one edge of each role. At a row one may skip or choose distinct allowed offsets for its two signs. Neither role can be used twice. The transition joins paths and pairs the remaining endpoints, but closing a path is allowed only if it is the sole component, giving the terminal state. Shifting past a live slot is impossible. These rules are exact: any valid simple connected cycle scans to a terminal word, and every terminal word has disjoint roles, valid offsets and one component.

The scanner encodes each slot by five bits (unused 0, complete 1, or 2+2j plus live / 3+2j minus live, with partner j). The newest slot in every stored state is empty. Thus the first ten slots fit in an exact 50-bit integer, the eleventh is a separate five-bit key and the twelfth is implicitly empty. The replay regenerates 4,300,002 reachable states and 15,606,669 arcs. It verifies every edge inequality for an integer potential h with initial h=0 and terminal h=19, using row weight q_plus−q_minus−14 for q=(0,0,137,159,170) in S order, and skip weight zero. Reduced slack h(v)−h(u)−weight is a nonnegative integer on each arc. On the requested profile total slack is exactly 14N−159m+19.

## Modular lower certificate

Write A=p_9, D=p_10, T=p_11. Track the additive finite quotient

    (D−2A−T mod 42, A+T mod 2).

For a walk on the ray this is (m mod 42,0). The standalone exact replay first computes unconstrained prefix and suffix minimum slack, discards states whose two minimum distances sum to more than 21, then computes bounded shortest paths in the quotient product. No walk of slack at most 21 can visit a discarded state, because its actual prefix and suffix slacks are at least the unconstrained minima. All edge slacks are nonnegative, so no path of interest can pass above the cap and return below it. A zero self-skip may be omitted in the reversed adjacency since it changes neither state nor labels nor slack.

Only 24,134 sweep vertices survive the slack gate. The 84-fold product allocates 2,027,256 residue slots; the forward and reverse bounded closures reach 479,849 and 474,994 pairs respectively. The resulting exact terminal minimum at each residue (r,0) is

    sigma=[5,0,9,4,13,8,17,12,21,16,11,6,15,10,19,14,9,4,13,8,17,
           12,7,16,11,6,15,10,5,14,9,4,13,8,17,12,7,2,11,6,15,10]

indexed by r=0,...,41. Since all minima are at most the cap, this gives N≥(159m−19+sigma[m mod42])/14 universally. Here the slope denominator 14 alone does not encode the whole sharp residue law.

## Repair and repeat at state 4

Three explicit zero-slack loop words U,V,Z each return from state 4 to state 4. The replay generates them from the U,V_h,Z recipes in [the wide-menu constructive notes](adaptive-upper.md), with a=9 and h=3, and independently verifies every loop transition, slack, signed projection and row cost. The resulting vectors (A,D,T;cost) are

    U=(−8,20,−6;76), V=(−1,1,3;38), Z=(1,1,−1;9).

For each first positive m=1,...,42, the replay selects a prefix and suffix through state 4 with combined slack sigma[m mod42]. It uses forward and reverse bounded shortest paths, with reverse r negated and reverse parity unchanged. If the joined path's projection is (A,D,T), solve

    x=(m−D+2A+T)/42,  y=7x−(A+T)/2,  z=15x−(3A+T)/2.

For every first positive residue the replay finds a split with all three exponents integral and nonnegative. Inserting U^x V^y Z^z at the split repairs the projection while keeping the slack. The source physically verifies the full signed profile, both matchings' separate injectivity, equal column sets and a single connected cycle for every repaired seed.

The verified loop U V^7 Z^15 returns to state 4 with full signed profile (378,−420,0,42,0) and costs 477 rows. Inserting it arbitrarily often proves the upper bound at every later positive representative. The replay additionally verifies two rounds of pumped physical cycles, 126 witnesses total.

Finally any eventual constant-drift step P must have drift 159P/14, by iteration and the established limiting slope. It must therefore preserve the period-42 correction under shifting residues by P. The unique zero of sigma is at residue 1, so 42 divides P. This proves the least step.

## Replay scope

Run `node --expose-gc --max-old-space-size=700 a9.js`. Native Node v24.22.3 exited zero in 16.74 seconds. Node.js is the only dependency; the finite graph, potentials, constrained minima, repair seeds and witnesses are regenerated without external solver or inputs. This is exact integer computational verification plus the sweep/pumping argument, not Lean verification of the whole theorem.
