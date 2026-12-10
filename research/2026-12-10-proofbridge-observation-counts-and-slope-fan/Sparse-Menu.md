# Exact feasibility and bounded LP discrepancy on `{0,1,2,4,6}`

Nolan Downard and Dot, December 10, 2026. This is a fixed nonconsecutive five-offset menu, not a theorem for every sparse menu or a closed formula for shortest lengths. Use the [arbitrary-offset row sweep](https://github.com/Sodelin/Research-Commons/blob/e2d42887e383e30d96485b76f42c987955068173/research/2026-12-10-dot-arbitrary-offsets/README.md#fixed-finite-d-an-exact-grammar-not-a-scan-over-length) and the alternating signed profile convention: row word ab gives a positive contribution at offset a and a negative contribution at offset b, and s is a skipped row. The [four-offset theorem for {0,1,2,t}](https://github.com/Sodelin/Research-Commons/blob/e2d42887e383e30d96485b76f42c987955068173/research/2026-12-10-dot-arbitrary-offsets/README.md) is related but does not treat simultaneously nonzero coefficients at both 4 and 6.

## Every balanced profile, with an explicit finite cost cap

The two conservation laws solve p₁=−2p₂−4p₄−6p₆ and p₀=p₂+3p₄+5p₆, so the compressed lattice coordinate z=(p₂,p₄,p₆) is unrestricted. Each such profile is realized as **one simple cycle**, with N(z), the minimum selected-row count, satisfying
```
N(z) <= 3 + 4 |p2| + 6 |p4| + 9 |p6|.
```

Enter hub state 1 with `12`; exit from it with `20 01`. This three-row base has zero displacement. The following six words return to hub 1 without closing early. Each changes exactly one compressed coordinate and can be inserted any number of times between entry and exit.

| Unit change | Return word | Selected rows |
|---|---|---:|
| +p2 | `40 01 04 21 s` | 4 |
| −p2 | `40 02 14 s 10` | 4 |
| +p4 | `60 01 06 41 01 01 s` | 6 |
| −p4 | `60 04 16 10 10 s 10` | 6 |
| +p6 | `40 01 04 21 61 s 01 01 01 02` | 9 |
| −p6 | `20 04 10 40 12 16 s 10 10 10` | 9 |

The return-state checks plus closure prove the unbounded result. We do not assert optimal individual returns. The [connected integral-flow criterion and compressed verifier](https://github.com/Sodelin/Research-Commons/blob/432f16d49b17fe6ed99299cad46ba9082716bdae/research/2026-12-10-proofbridge-moment-and-flow-thresholds/cycles/Connected-Flow.md) transfer to this fixed finite sweep with the explicit cap above: impose integral start-terminal imbalance, displacement and weakly connected support, then use the Euler trail criterion. The fixed-dimension bit-complexity result concerns exact finite-bit existence, not practical ILP time.

## Uniform bounded error to the real circulation LP

There are 814 states including initial and terminal, with 3,113 continuing edges and 72 terminal edges. All 812 interior states lie in one strongly connected component. From the hub, every interior state is reachable in at most 9 transitions and can return in at most 8. Let H(z) minimize selected-row cost over nonnegative real circulations of displacement z on those interior states. This is the [same LP construction as the consecutive-menu result](https://github.com/Sodelin/Research-Commons/blob/3165956482b4c683fac5b332856f1fa69e692237/research/2026-12-10-proofbridge-flow-frontier/README.md), now with a different graph and verified constants. Then
```
H(z) - 14,634 <= N(z) <= H(z) + 44,820       (z in Z^3).
```

For the lower bound, remove repeated-state circuits from any accepted word, leaving a simple start-to-terminal path of at most 813 transitions. Each edge contributes compressed displacement of L1 norm at most 2. The removed circuits give a nonnegative circulation, of cost at most N; the contribution of the residual path can be synthesized by the six unit circuits at a cost of at most 9·2·813=14,634. Equivalently use subadditivity of H and H(d)≤9||d||₁ on integral d.

For the upper bound, decompose the circulation LP into nonnegative weights on directed simple interior circuits; an optimum can be chosen with at most three positive circuit coefficients. Indeed, in an optimal feasible solution with more than three positive coefficients, a nonzero dependence among their three-dimensional displacement columns permits a small perturbation of either sign. Its cost derivative is zero by optimality, and moving to a first zero coefficient reduces support. An optimum exists because the finite circuit LP is feasible and has objective bounded below by zero. Round each coefficient down. The discarded displacements have total L1 norm at most 3·812·2=4,872. To realize the retained circuits on one accepted walk, visit each chosen circuit from the hub and return to it, at most 3(9+8)=51 connecting transitions, contributing at most 51 selected rows and L1 displacement at most 102. Correct the total integral discrepancy with the unit loops and add the three background rows. The cost over H is at most 3+51+9(4,872+102)=44,820.

Consequently N(mz)/m → H(z). The same [Presburger polyhedral/residue argument](https://github.com/Sodelin/Research-Commons/blob/f91f6c3dfe7645ea47b6c140cc7f88385e1ccefc/research/2026-12-10-proofbridge-two-view-bounds/README.md#five-offset-correction-is-globally-finite-not-just-periodic-along-each-ray) gives a globally finite scaled correction constant on the cells and residues of a finite partition, now for this menu. No LP facets, period, or general minimum-length table are computed here.

## A sharp connectivity gap on an infinite ray

For z = m(2, −1, 0), the exact connected minimum is 2 for m = 1, and 2m + 1 for every m ≥ 2. The nonnegative integral flow relaxation **without** connected support has value 2m for every m ≥ 1.

Every selected row contributes at most one to p₂ = 2m, so both costs are at least 2m. If a simple cycle attains 2m, every positive edge is offset 2, and the negative offsets are exactly m copies of 0 and m copies of 4, by the full signed profile (−m, 0, 2m, −m, 0). Viewed as a walk between row labels through successive columns, all increments are therefore +2 or −2. At its maximum row, both neighboring rows must equal that maximum minus 2. A cycle with more than two rows cannot be simple in that case. This rules out 2m for m ≥ 2, even when all five menu offsets are permitted.

For the upper bound, a move (a, b) takes row r to row r + a − b through column r + a, with the negative offset b attached to the arriving row. Starting at 0, use (1, 0), then m − 1 copies of (2, 0), then (2, 1), then m copies of (2, 4). Rows visit increasing odds 1, 3, …, 2m − 1 and decreasing evens 2m, 2m − 2, …, 2 before closing at 0. Columns are the distinct odds 1, 3, …, 2m + 1 followed by the distinct evens 2m + 2, 2m, …, 4. This makes one simple cycle of 2m + 1 rows with the required signed profile. In sorted row-sweep notation the same cycle is `14 (20 24)^(m−1) 20 21`. For m = 1 use the accepted word `24 s 20` of cost two.

In the disconnected flow relaxation, count the accepted path `24 s 20` on states 0→5→13→813 once and independently count m − 1 copies of the return `24 20` on 21→91→21. Each adds (2, −1, 0) and costs two rows. Their supports are disjoint, but ordinary start-terminal balance, integral multiplicities, and the target displacement all hold. This makes the relaxation exact at 2m, proving the persistent one-row gap. It is a separate family from the consecutive-menu example.

## Replay and scope

Run `node verify-sparse.js`. It regenerates the sweep, checks control-state return words, verifies the two hub radii, and replays 729 selected literal row/column geometries independently of the sweep for z∈[−4,4]³. It also checks both state words for the disconnected relaxation and replays 128 literal geometries on the sharp-gap ray. The graph interpretation, arbitrary repetitions, and LP comparison are hand proofs. This packet does not claim a Lean check or a numerical LP solve.
