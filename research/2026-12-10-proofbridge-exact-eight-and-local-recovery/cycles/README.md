# Exact finite lengths on the remaining diameter-six sample rays

Nolan Downard and Dot, December 10, 2026. Use the existing row sweep for one alternating simple bipartite cycle and three signed profile coordinates. N(z) is the minimum selected rows, half the edge length. The previously certified fan supplies the slopes; the result here supplies the **finite minimum for every positive integer multiple**, plus exact lengths on three full conical tails.

| Offset menu | Coordinates | Ray z | Exact N(mz), m>=1 |
| --- | --- | --- | --- |
| {0,1,3,4,6} | (p3,p4,p6) | (-1,0,0) | ceil((7m-1)/2) |
| {0,2,3,4,6} | (p0,p4,p6) | (0,0,-1) | ceil((17m-5)/3) |
| {0,1,2,4,6} | (p2,p4,p6) | (-5,0,1) | ceil((25m-5)/4) |

None of these rays has an exception to rounding. In combination with the earlier 107/15, 51/11 and 133/12 results, this gives exact finite formulas on the maximum-denominator sample ray of each of the six diameter-six menu classes. It does not assert exact minima on all profiles of any of the six menus.

## Exact lower certificates

For the three menus, respectively use the displacement numerator q, positive denominator B, and intercept numerator k:

    q=(-7,-7,-13),    B=2, k=-1;
    q=(12,-7,-17),    B=3, k=-5;
    q=(-9,-13,-20),  B=4, k=-5.

The verifier regenerates the three raw sweep graphs and computes integer potentials by shortest-path relaxation for each edge weight Bn-q·d, where n is its selected-row cost and d its profile increment. It checks h(initial)=0, h(terminal)=k, and Bn-q·d+h(u)-h(v)>=0 on every raw transition. Telescoping gives the global lower bound F(z)=ceil((q·z+k)/B). All checks use the full raw graphs. In the second menu, the previously identified dead two-state component has no terminal continuation and cannot affect accepted walks.

## Literal bases and exact pumps

The residue bases and all pump words are in certificate.json. For clarity, the pumps' displacements and costs are:

| Menu | Common pump state | A (displacement; rows) | B' (displacement; rows) | C (displacement; rows) | Ray-step pump counts (A,B',C) |
| --- | ---: | --- | --- | --- | --- |
| {0,1,3,4,6} | 1 | (-2,0,0); 7 | (0,1,-1); 3 | (-1,3,-2); 6 | (1,0,0) |
| {0,2,3,4,6} | 199 | (1,0,0); 4 | (-1,-1,-1); 4 | (1,2,-1); 5 | (1,2,1) |
| {0,1,2,4,6} | 69 | (-3,-1,1); 5 | (-5,1,0); 8 | (-4,0,1); 4 | (1,1,3) |

Every return is tight and restores the same sweep state. The checked smallest positive residue bases attain F(mz) for m=1,2; 1,2,3; and 1,2,3,4 respectively. The even base in the first menu is a useful exception to **common-port availability, not to length**: its literal word 16 10 10 60 13 10 13 visits state 2, not state 1. Rotate the A pump to state 2, giving 10 60 13 13 10 16 s 10. It is still tight with displacement (-2,0,0) and cost seven. The odd seed 13 10 10 uses the original port 1 pump. The other two menus use their common ports in all residue seeds.

For any ray index, choose the seed in its residue class. Inserting each counted return at its first required departure gains respectively 2z, 3z or 4z at cost 7, 17 or 25, leaving the seed terminal path intact. This gives arbitrary repetitions, not just tested m.

## Three exact conical tails

The same lower bound is attained throughout all nonnegative-integer pump translates of each menu's cone skeletons, which need not be the same as the ray seeds. For each menu the three pump vectors have determinant of absolute value B and lie in the kernel of z↦q·z mod B. The skeletons furnish all B distinct residues, proving surjectivity and that the pump lattice is exactly the kernel.

Let (a,b,c) denote real coordinates in the displayed pump basis. The certificate checks that the componentwise maxima of the skeleton coordinates are respectively

    (1,0,2)/2,    (1,4,3)/3,    (4,3,5)/4.

Every integer profile with (a,b,c) componentwise at least its menu's thresholds can subtract its own residue's skeleton and obtain nonnegative **integer** pump counts, giving N(z)=F(z) throughout the tail. This does not characterize the staircase boundary outside the finite union of displayed translates.

## Replay

Run node verify.js with certificate.json. It checks 3,205, 3,165 and 3,185 local potential inequalities, all return words, the alternative rotation of the A pump, base and skeleton costs and displacements, the three pump lattices and tail thresholds. It directly checks 128 literal ray cycles per menu and 128, 192 and 256 literal cone cycles by pairing signed columns and confirming one row cycle. Arbitrary pumping and the lattice-tail argument are hand proofs. No Lean verification is claimed here.

## Consolidated exact sample formulas

Here are the six maximum-reduced-denominator example rays from the [complete diameter-six fan packet](https://github.com/Sodelin/Research-Commons/blob/b4197fb05687f18c4a1094428c4ba4449bc05038/research/2026-12-10-proofbridge-overlap-observation-and-diameter6/cycles/README.md), with exact row counts for every positive m. Use the coordinates named in that packet. Brackets are 0/1 indicators.

| Menu | Ray z | N(mz) |
| --- | --- | --- |
| {0,1,2,3,6} | (−4,−1,1) | ceil((107m−20)/15)+[m≡2 mod 15] ([proof](https://github.com/Sodelin/Research-Commons/blob/02b47441273009eb0be48c6b28a7cdf4b7f85097/research/2026-12-10-proofbridge-fixed-views-and-fifteenth-ray/cycles/README.md)) |
| {0,1,2,4,6} | (−5,0,1) | ceil((25m−5)/4) |
| {0,1,2,5,6} | (−3,2,−1) | ceil((51m−13)/11)+[m≡5 or 8 mod 11, or m=3] ([proof](https://github.com/Sodelin/Research-Commons/blob/43120665c7df2fcb030450ffc6e7bb34c7da224a/research/2026-12-10-proofbridge-sharp-projections-and-sparse-rays/cycles/README.md)) |
| {0,1,3,4,6} | (−1,0,0) | ceil((7m−1)/2) |
| {0,1,3,5,6} | (0,−5,3) | ceil((133m−14)/12)+[m=1 or m=2] ([proof](https://github.com/Sodelin/Research-Commons/blob/43120665c7df2fcb030450ffc6e7bb34c7da224a/research/2026-12-10-proofbridge-sharp-projections-and-sparse-rays/cycles/README.md)) |
| {0,2,3,4,6} | (0,0,−1) | ceil((17m−5)/3) |

[The standalone Lean arithmetic](../RoundedRays.lean) checks the three new rounding and periodic-step identities, not the graph sweep or its geometric interpretation.
