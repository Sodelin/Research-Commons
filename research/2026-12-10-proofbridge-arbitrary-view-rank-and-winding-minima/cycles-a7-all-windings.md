# Exact 40-period length profile on the five-offset menu {0,1,7,8,9}

## Statement

Consider a simple alternating bipartite cycle, with integer row and column coordinates, and each edge column minus row in S={0,1,7,8,9}. Its signed profile p_t is the number of positive t-edges minus the number of negative t-edges. Let N(m) be the minimum number of rows (half the edge count) for the signed profile (7m,−8m,0,m,0) in S order, where m is a positive integer. Then

    N(m) = (47m − 7 + sigma[m mod 40])/5,
    sigma = [2,0,3,1,4,2,5,3,6,4,7,5,3,6,4,2,5,3,6,4,
             2,5,3,1,4,2,5,3,6,4,2,5,3,1,4,2,5,3,1,4].

Thus N(m+40)=N(m)+376 from m=1, and 40 is the least positive drift period even if one permits a finite transient. The exact slope is 47/5; the smallest valid integral round-up of the affine lower bound (47m−7)/5 misses by one for residues 6,8,10,11,13,16,18,21,26,28,31,36 modulo 40, and never misses otherwise.

This resolves the full positive ray, rather than just the previously reported m=4,5. The result does not cover other profiles or other menus.

## Finite sweep

Translate the minimum selected row to 0 and scan rows in integer order. At the current row x the 10 slots represent columns x+j (0≤j≤9); no earlier column can be reached by a later row. A slot's two bits record whether it is used in the positive and negative roles. The live slots with exactly one role filled are paired by the paths in the already scanned graph. Unused and completed slots have no partner. Each row is either skipped or given a pair (a,b) of distinct allowed offsets specifying a positive and a negative edge; the corresponding role bits must be free. A selected row extends, joins, or creates path components. If its columns are already paired, the row closes their component, which is admissible only when these are the only live endpoints. It then reaches terminal without scanning further rows. Otherwise the two other endpoints of the merged path are paired, and a sweep advance shifts all slots one position. Advancing past a slot with only one filled role is impossible. The empty-state skip loop, or any loop that simply skips with state unchanged, can be omitted without changing acceptance or weights. A completed component is never retained in a nonterminal state.

The construction gives precisely all simple connected cycles: a valid cycle has exactly one edge in each role at every used row and column, and cannot close before all its rows are scanned; conversely a terminal word has matched roles and the final single closed component. Role injectivity and the distinct-offset condition give simple edges. The standalone replay regenerates the 136,338 reachable states and 507,341 arcs (including the empty skip loop).

## Lower certificate: modular reduced costs

Use integer edge weight w=q_a−q_b−5 on a selected row and zero on a skip, where q=(0,0,39,47,51) in S order. Compute h from the initial state by monotone longest-path relaxation and check every edge inequality h(v)≥h(u)+w, with h(initial)=0 and h(terminal)=7. Thus each edge's reduced slack h(v)−h(u)−w is a nonnegative integer, and for the requested profile the total slack of an accepted word is exactly

    5N − 47m + 7.

Track also the signed increment of r=p_8−3p_7−2p_9 modulo 40. The replay does bucket shortest paths on (sweep state, residue), retaining slacks 0 through 7 inclusive. Since all edge slacks are nonnegative, a path with total slack at most 7 never exceeds this threshold at a prefix. For residue i, the terminal's minimum slack is precisely sigma[i] (every entry is ≤7). This proves the lower certificate for any word on the requested ray, whose residue is m modulo 40. No claim about the full profile was required in this relaxation.

## Upper certificate: repair and pump

The replay finds three explicitly given words U,V,Z returning from state 4 to itself. Every used arc is tight (zero slack). Their (p_7,p_8,p_9; row cost) vectors are respectively

    U = (−6,14,−4;44),   V = (−1,1,2;22),   Z = (1,1,−1;7).

For each of the 40 first positive m values, split a minimum-slack path at state 4. The prefix and suffix candidates come from forward and reverse bucket shortest paths on the same residue graph. If their concatenation has projection (a,d,t), then append at the split x copies of U, y of V, and z of Z, where

    x=(m−d+3a+2t)/40,   y=10x−a−t,   z=16x−2a−t.

For each m=1,...,40 at least one tested split residue has all three exponents integral and nonnegative. The corrected word has projected profile (0,m,0) and the required minimal slack. The standalone replay physically checks all 40 resulting words, including equal column sets, single-cycle traversal, the full signed profile and the claimed N. The small residue computation is a certificate, not an extrapolation from sample lengths.

The same split allows any number of extra repetitions of U V^10 Z^16. That word returns to state 4 with exactly the full signed profile (280,−320,0,40,0) and costs 376 rows. Hence it preserves acceptance and extends each first-positive residue winner to every positive m in its residue. The replay physically checks the first two pumped rounds as well (120 total literal checks); arbitrary repetitions follow from the verified return state.

Finally, any eventual constant drift over a positive step P must equal 47P/5, by iteration and the established limiting slope. Then the formula requires sigma to be invariant under translation by P on Z/40Z. Its unique zero at residue 1 forces 40 to divide P, proving least period.

## Replay boundary

Run `node --max-old-space-size=700 verify-cycles-a7-all-windings.js` alongside this note. Native Node v24.22.3 reproduced the 136,338 states, 507,341 arcs, terminal potential 7, all 40 modular lower values, 40 seeds and 80 literal pumped examples in about four seconds. This is a finite, exact-integer computational certificate plus the sweep and pumping argument above, not a Lean verification of the complete result.
