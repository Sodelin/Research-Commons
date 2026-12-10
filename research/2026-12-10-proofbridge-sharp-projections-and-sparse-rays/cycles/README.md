# Exact finite lengths on two more diameter-six rays

Nolan Downard and Dot, December 10, 2026. Use the continuing row sweep, signed profile coordinates, and connected simple-cycle interpretation of the earlier five-offset fan. N(z) counts selected rows; the minimum edge length is 2N(z).

| Menu | Profile coordinates | Ray z | Exact N(mz), m>=1 |
| --- | --- | --- | --- |
| {0,1,2,5,6} | (p2,p5,p6) | (-3,2,-1) | ceil((51m-13)/11) + [m=5 or 8 mod 11, or m=3] |
| {0,1,3,5,6} | (p3,p5,p6) | (0,-5,3) | ceil((133m-14)/12) + [m=1 or m=2] |

The first ray has two persistent one-row losses plus a single early exception. The second has only two early exceptions and thereafter always attains the rounded affine lower bound. The normalized corrections have minimum eventual periods 11 and 12 respectively, since the formulas attain those periods, and the reduced slopes force any correction period to be a multiple of the corresponding denominator.

## Lower bounds and exclusions

For the first and second menus take respectively

    (q,B,k) = ((-24,-39,-57),11,-13), ((-38,-74,-79),12,-14).

The verifier checks integer potentials h on all 4,081 and 4,101 respective transitions, making Bn-q·d+h(u)-h(v) nonnegative on each edge of row cost n and profile increment d. The initial height is zero and the terminal height is k. An accepted path of total row cost n and displacement z has slack Bn-q·z-k, giving the global rounded bound

    F(z)=ceil((q·z+k)/B),     r(z)=B F(z)-q·z-k.

The persistent losses of the first ray need a separate constraint. Put ell(z)=p2+3p5+p6. In the product of the sweep with accumulated slack, keep only states reachable from initial layer zero and reaching the specified terminal layer. The checked longest-path potentials give:

| Total slack | Live layered states | Live transitions | Maximum ell on accepted paths |
| ---: | ---: | ---: | ---: |
| 0 | 10 | 12 | -1 |
| 1 | 27 | 31 | 5 |

These upper bounds follow by telescoping ell(d)+H(u)<=H(v) on the live graph; relaxation constructs potentials with the stated endpoint values. Hence N(z)>=F(z)+1 whenever r=0 with ell>-1, or r=1 with ell>5. Along the ray ell(mz)=2m, and r=0 and r=1 occur precisely at m=5 and m=8 modulo 11, respectively. This rules out rounded attainment at every positive index in those classes.

The remaining early losses are excluded by a different exact finite reachability test: for m=3 in the first menu and m=1,2 in the second, cap rows at F(mz) and require the corresponding terminal slack. In reverse, record (state,slack) pairs that can reach that exact terminal slack. In forward search retain the full state, row count, three displacement coordinates, and slack; discard states that cannot reach the terminal slack or need more correction in one coordinate than the remaining row count permits. The exhausted forward sets have 111, 23 and 118 states respectively and contain no target. Because every selected row changes any coordinate by at most one and skips change none, the pruning loses no candidate with the specified cost.

## Upper bounds by two-port pumps

The auxiliary certificate gives skeleton words for all residues of each denominator, as well as the small early words. Each skeleton visits both ports. At a port, a pump is a closed zero-slack walk and can be inserted before the skeleton's first departure from that port. Insert every pump assigned to the same port in the displayed order. The returns restore the sweep state, so the base path and the visit to the other port remain valid.

| Menu | Pump | Port | Displacement | Rows |
| --- | --- | ---: | --- | ---: |
| {0,1,2,5,6} | A | 36 | (-2,1,-1) | 6 |
| | B | 36 | (-3,1,0) | 3 |
| | C | 185 | (-5,7,-5) | 12 |
| {0,1,3,5,6} | A | 1 | (1,-1,0) | 3 |
| | B | 1 | (-3,-5,4) | 14 |
| | C | 172 | (0,-9,6) | 16 |

For the first menu, A+7B+2C adds 11 ray copies at cost 51. For the second, 9A+3B+4C adds 12 ray copies at cost 133. The augmented bases in certificate.json attain the formula for each residue, and repeats extend them across the residue class without changing its slack. The early literal words fill any indices before those bases. This proves exact finite lengths for every positive m rather than an extrapolation of tested m.

## An exact conical tail for each menu

For each menu equality also holds at every translate of a listed skeleton displacement by a nonnegative integer combination of A,B,C. In the first menu the exact formula on those translates is F(z)+[r=0 and ell>-1, or r=1 and ell>5]; in the second it is just F(z). This follows from the global lower bounds and from inserting the checked tight returns in each skeleton. In the first menu the secondary test, when relevant, remains true under pumping since ell(A)=ell(B)=0 and ell(C)=11.

The pump lattices have determinant of absolute value 11 and 12, respectively, and equal the kernels of z↦q·z modulo the denominator, since each pump is tight and the residue map is surjective. One skeleton represents each residue class. Coordinatewise maxima of the real skeleton coordinates in their pump basis are respectively (14,14,21)/11 and (21,30,16)/12. Thus these exact formulas cover every integer profile whose three real pump coordinates exceed or equal those componentwise thresholds: subtract its own residue's skeleton and use the resulting nonnegative integer pump counts. This is a full conical tail for each menu, not a universal finite-length formula.

## Replay and scope

Run node verify.js with certificate.json. It regenerates both graphs, checks the two primary potentials, the first menu's two secondary layered potentials, exact early exclusions, the two pump lattices and all skeleton words. It tests 128 literal ray cycles for each menu and 704 and 768 literal cone cycles respectively, pairing signed columns and checking the induced row permutation is a single cycle. The arbitrary repetition and conical-tail arguments are hand proofs. The full sweep geometry, dynamic search, and early exclusions are not Lean-checked.

[SecondaryLayer.lean](../SecondaryLayer.lean) checks both finite weighted potential snapshots and telescopes them along arbitrary paths on those snapshots; node verify.js --secondary-snapshot regenerates them from the actual sweep. [OtherRayArithmetic.lean](../OtherRayArithmetic.lean) checks the rounding residues and period arithmetic. Neither Lean file is a full proof of the geometry.
