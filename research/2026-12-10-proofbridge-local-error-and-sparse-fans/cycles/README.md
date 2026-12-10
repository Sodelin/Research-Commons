# Exact sparse five-offset slope fans and a quarter-slope exact ray

Nolan Downard and Dot, December 10, 2026. This extends the [complete consecutive-offset fan](https://github.com/Sodelin/Research-Commons/blob/4ac1f8f1/research/2026-12-10-proofbridge-observation-counts-and-slope-fan/cycles/README.md) to both reflection classes of integer five-offset menus of diameter 5, the smallest possible diameter for a nonconsecutive five-element menu. Normalize the smallest offset to zero. The omitted offset is one of 1,2,3,4, and reflection swaps 1 with 4 and 2 with 3. Representatives are S={0,1,2,3,5} and T={0,1,2,4,5}.

Use the same signed alternating simple bipartite cycles on row/column integers, with permitted differences in the chosen menu, and let N(z) be the minimum number of selected rows, half the edge length. For the menu {0,1,2,s,5} record z=(p0,ps,p5). The two balance equations uniquely recover p1=-2p0+(s-2)ps+3p5 and p2=p0+(1-s)ps-4p5. Thus each integer z represents exactly one balanced integer profile.

## Complete asymptotic fans

| Menu | States | Edges (internal) | Certified cuts | Dual vertices | Denominator-4 vertices |
| --- | ---: | ---: | ---: | ---: | ---: |
| S={0,1,2,3,5} | 174 | 705 (656) | 36 | 34 | 2 |
| T={0,1,2,4,5} | 222 | 909 (824) | 49 | 44 | 6 |

The full vertex lists are the V arrays in certificate.json. For either menu, with entries (q,den,k),

    H(z) = max q·z/den,
    N(z) >= max ceil((q·z+k)/den),
    |N(z)-H(z)| <= 10000.

Consequently H(z) is exactly lim_{m→∞} N(mz)/m, not just a relaxation on either graph. Both menus have a slope with reduced denominator four at an integer profile: H_S(0,-1,1)=15/4 and H_T(0,-2,1)=15/4. The consecutive fan's denominators were only one and two, so this is a genuine effect of the gap. These are exact slope formulas, not full exact formulas for N.

**Sweep transfer.** The old row-order invariant uses five column slots now, with only the chosen offsets allowed for the two opposite-sign edges at a selected row. A slot tracks its incoming and outgoing signs, and a directed path component records its ordered pair of unfinished endpoint columns. A selected row either starts a path, extends a path, joins two paths, or closes a path; closing is admitted only when that path is the sole remaining component. A skipped row adds no edge. A slot can expire only empty or with both signs, since future rows cannot reach it. These invariants prove both directions of the simple-cycle correspondence as in the consecutive construction. Removing offset 4 or 3 changes the allowed choices, not these invariants. Reflection across the menu, via (row,column)↦(-row,5-column), relabels the profile and preserves length.

**Polar certificate.** For each menu consider the circulation LP on nonempty continuing sweep states with fixed net profile displacement, as in the [earlier LP theorem](https://github.com/Sodelin/Research-Commons/blob/3165956482b4c683fac5b332856f1fa69e692237/research/2026-12-10-proofbridge-flow-frontier/README.md). The dual feasible set requires lambda·d(C)<=cost(C) on every internal directed circuit. Each listed cut is the displacement and cost of a checked closed internal word, and the six signed unit-word cuts already bound the candidate polytope. Triples of cutting planes, by exact integer Cramer determinants, give the listed vertices. Conversely, for each vertex lambda=q/den an integer potential h obeys den·cost(e)-q·d(e)+h(u)-h(v)>=0 on every transition, so every circuit inequality holds at that vertex and throughout the candidate polytope. Linear programming duality gives H. The same inequality telescopes from the initial to terminal states with h(initial)=0 and h(terminal)=k, giving the global affine lower bounds. A tight accepted path certifies the unrounded intercept for each listed slope, not a classification of affine bounds at other slopes.

**From circulation to actual minima.** The base 12 10 goes through hub 1, has cost 2 and displacement (-1,0,0). The six signed unit loops at hub 1 each cost at most 7, so any integer profile is attained and H(v)<=7||v||_1. Every nonempty internal state is reachable from hub 1 and returns to it within r transitions, with r=6 and 7 respectively. Let M be the number of nonempty internal states (172 and 220). Erase internal circuits from any accepted path until its residue is simple, after dropping initial skips. Its residue displacement has L1 norm at most 2(M+1), so H(z)<=N(z)+14(M+1) by adding its cost estimate to the feasible circulation constituted by the erased circuits.

For the other direction, cycle decomposition reduces the circulation LP to nonnegative multiples of simple circuit columns in dimension three. An optimal solution can be taken with at most three nonzero multiples: a dependence of more than three displacement columns allows a perturbation in both signs, which has cost zero at an optimum and can eliminate a positive multiple. Round each down. The missing displacement costs L1 norm at most 6M before connectors. Insert the rounded circuit powers into the base using forward/back paths at hub 1 (at most 6r connector transitions), and correct all remaining integer displacement with unit loops. Including the base, the error is at most 2+6r+7(6M+12r+1), which is 7773 and 9879 respectively. This proves the asserted uniform bound.

## Exact length on one quarter-slope ray

For S and z=(0,-1,1), every integer m>=1 satisfies

    N(mz) = ceil((15m-6)/4) + [m=2 (mod 4) or m=3].

Take q=(-10,7,22), den=4, k=-6. The total nonnegative slack of a path at mz with n selected rows is 4n-15m+6. In the tight graph the unique simple initial-terminal path is 52 12 12 12, with p3=0. There are just three internal simple circuits. The only one with nonzero p3 has displacement (0,-2,1) and lives on states {101,123}, disjoint from the base path and the two other simple circuits. In reverse insertion after removing simple circuits, this one cannot be attached to any tight accepted walk. Thus p3 always vanishes at zero slack, and m=2 mod 4 cannot attain the rounded lower bound. At m=3, the rounded lower bound is ten rows and slack at most one. The exact 589-state closure in the verifier excludes the target: bound the remaining coordinate corrections by the number of selected rows left, and check every admissible continuation. This addresses the single exceptional index, not an unbounded computation argument.

For attainment, the certificate lists optimal literal words for m=1,2,3,4,5,7. Those for 2,4,5,7 visit states 19 and 101. At state 19 the words 15 s 10 50 12 12 and 52 02 12 are tight returns of displacements A=(-2,0,0) and B=(1,0,1), costing 5 and 3. At state 101 the word 53 13 is a tight return of displacement C=(0,-2,1) and cost 2. For t pump copies, trace the chosen base word: before the first base-word departure from state 19 insert t copies of the A word followed by 2t copies of the B word; before the first base-word departure from state 101 insert 2t copies of the C word. Each insertion returns to the same state, so the original base order and endpoint are preserved, even if the base visits 101 before 19. The total added displacement is t(A+2B+2C)=4t z and cost 15t. The four bases cover their residue classes, with m=1 and m=3 supplied separately. The indicator is therefore periodic beyond the single early exception.

## Replay and status

Run node verify.js (no packages). The verifier regenerates both graphs, checks hub access, all closed cut words, exact polar vertices, all transition potentials, explicit unit returns, the quarter-ray tight circuit census, and the m=3 exclusion closure. It also checks 343 literal cycle geometries for each menu on small integer profiles and 128 literal cycle geometries for the quarter ray, directly from the selected rows and columns. The sweep correspondence, uniform circulation transfer, and unbounded pump proof are hand arguments. The sweep and polar enumeration are not Lean-checked.

The standalone [QuarterRay.lean](../QuarterRay.lean) kernel-checks the rounded arithmetic at the seven small indices and the exact +15 step of the stated formula for m≥4. The finite sweep proof and pump words above, not that arithmetic file, establish that the formula equals the actual cycle minimum.
