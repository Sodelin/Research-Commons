# Complete five-offset slope fans at diameter six

Nolan Downard and Dot, December 10, 2026. This extends the exact consecutive fan and the two smallest-gap fans. The claim concerns slopes of minimum edge lengths for the alternating single simple bipartite cycles of the existing sweep model. The exact finite length on every profile is not claimed. The last section carries forward an exact diameter-five ray.

Normalize the offset menu to contain 0 and 6. Choosing three of the five internal offsets gives ten menus. Reflection of the offsets about 3 preserves literal cycle lengths and leaves six classes. The table covers all six. Let N(z) be the minimum selected rows, half the edge length. Write z as the three signed profile counts at the displayed coordinates. In each row the two omitted offsets are consecutive, say j,j+1, so sum and weighted-sum balance recover their integer counts uniquely: with S0 and S1 the sum and weighted sum over the three recorded coordinates, the missing counts are S1-(j+1)S0 and jS0-S1.

| Menu | Coordinates | Raw states | Live internal edges | Cuts | Polar vertices | Example z | Exact H(z) |
| --- | --- | ---: | ---: | ---: | ---: | --- | ---: |
| 0,1,2,3,6 | 2,3,6 | 650 | 2464 | 65 | 50 | (-4,-1,1) | 107/15 |
| 0,1,2,4,6 | 2,4,6 | 814 | 3100 | 49 | 40 | (-5,0,1) | 25/4 |
| 0,1,2,5,6 | 2,5,6 | 1034 | 3924 | 80 | 64 | (-3,2,-1) | 51/11 |
| 0,1,3,4,6 | 3,4,6 | 822 | 3120 | 51 | 36 | (-1,0,0) | 7/2 |
| 0,1,3,5,6 | 3,5,6 | 1042 | 3944 | 67 | 56 | (0,-5,3) | 133/12 |
| 0,2,3,4,6 | 0,4,6 | 806 | 3074 | 31 | 28 | (0,0,-1) | 17/3 |

For each menu use its complete signed list (q,den,k) in certificate.json. Then

    H(z) = max q·z/den = lim_{m→∞} N(mz)/m,
    N(z) >= max ceil((q·z+k)/den),
    |N(z)-H(z)| <= 60000.

Every example in the table attains the largest reduced denominator of its menu. In particular 107/15 is genuine at an integer balanced profile, not simply a rational entry in a dual table. Its complete signed profile on the first menu is (-1,5,-4,-1,1). The four- and five-diameter spectra had largest denominators two and four respectively. These statements are restricted to five integer offsets and the specified connected sweep problem.

## Exact certificates and why the graph must be trimmed

The standard row sweep now retains six column slots. An unfinished component is an oriented path port-pair, a column slot remembers which of its two signs has been used, and the row choices use only the specified menu. On expiring a column it is necessarily empty or signed twice; closing a cycle is admitted only when it closes the sole open path component. These invariants give the same two-way correspondence between accepted walks and single literal simple cycles as in the [consecutive sweep](https://github.com/Sodelin/Research-Commons/blob/4ac1f8f1/research/2026-12-10-proofbridge-observation-counts-and-slope-fan/cycles/README.md). The replay also independently checks literal row-column permutations.

We first discard states with no terminal continuation. For menu 0,2,3,4,6 the two states 276 and 386 are reachable but dead: their only respective choices are 60 and 06, which alternate forever and contribute zero net profile per pair. That menu has 3,080 raw continuing internal edges and 3,074 after trimming; its other internal states communicate with the hub. The other five menus have no dead state. This does not give a new slope from the dead loop, which costs two rows per pair of zero profile; it shows why automatic hub reachability on the entire reachable graph would be false.

On the trimmed graph the circulation LP is feasible for every integer profile and every real profile by the signed unit-loop witnesses at hub 1. Its dual feasible set consists exactly of the lambda satisfying lambda·d(C)<=cost(C) on all internal circuits C, by decomposition of circulations and finite linear-programming duality. Every cut in certificate.json comes from a checked closed internal word. Opposite signed unit cuts make the intersection bounded, and all cuts have positive cost, so it is full-dimensional. Enumerating all triples of cutting planes by exact integer Cramer determinants gives exactly the tabulated counts, 274 vertices in total. Conversely, at every listed q/den an integer h certifies den·cost(e)-q·d(e)+h(u)-h(v)>=0 on every usable transition; summing on circuits verifies all omitted inequalities. Hence the cut polytope is exactly the dual polytope. Summing the same inequalities on an accepted walk gives the affine bounds, since h(initial)=0 and h(terminal)=k. There is a tight accepted path for each listed slope, showing that k is exact for that slope before rounding.

To transfer the LP to finite minima, let M be the number of live internal states and r the larger of the forward and backward hub radii. Replay gives M<=1040 and r<=10, with each menu's own r and M. A short accepted base goes through hub 1, costs at most three rows, and has displacement (-1,0,0). Each signed unit return costs at most nine rows. Thus H(v)<=9||v||_1 and the base plus unit loops attain every integer target. Erasing repeated-state internal circuits from an accepted walk leaves a simple residue of displacement norm at most 2(M+1), giving H(z)<=N(z)+18(M+1). Conversely, use an optimal circulation on at most three simple circuit columns (linear dependence eliminates additional positive columns without increasing cost), round down their weights, and connect the circuit powers to the base through hub 1. Rounding loses norm at most 6M and the at most 6r connector transitions add norm at most 12r. Unit returns correct the remainder, so N(z)<=H(z)+base_cost+6r+9(6M+12r+1). Using the actual per-menu counts gives at most 57,198 rows of excess, proving the common 60,000 bound. This bound is deliberately not advertised as sharp.

## Carry-forward: the second diameter-five quarter ray

For T={0,1,2,4,5}, z=(p0,p4,p5)=(0,-2,1), all integers m>=1 satisfy N(mz)=ceil((15m-4)/4). The affine dual data are ((8,-16,-17),4,-4), rechecked here from the raw sweep. The four pumpable bases, all visiting state 17, are:

| m | Rows | Word |
| ---: | ---: | --- |
| 1 | 3 | 54 s 24 s 21 |
| 2 | 7 | 24 21 24 20 51 54 04 |
| 3 | 11 | 24 21 24 20 51 24 04 50 54 24 01 |
| 4 | 14 | 24 21 24 20 24 50 21 04 54 51 24 04 51 24 |

The tight return A=24 50 21 04 54 51 24 04 51 s 24 01 adds (2,-6,4) and costs 11; the tight return B=24 20 adds (-1,-1,0) and costs two. The combined return ABB adds 4z and costs 15. Insert any number before the first base departure from state 17. Every residue attains the affine bound, unlike the other quarter ray where one residue and an early index need an extra row.

## Reproduction

Run node verify.js with certificate.json. It verifies all cuts, vertices, potentials, useful/dead state counts, hub radii, unit-loop witnesses and sample fractions, along with 750 literal geometries for the six menus and 128 literal geometries for the carry-forward ray. The sweep correspondence, polar and bounded additive transfer, and pumping argument are hand proofs supported by exact finite certificates. No Lean coverage is claimed in this packet.

One consequence for the exact correction (not a determination of its period): the earlier [finite-state Presburger argument](https://github.com/Sodelin/Research-Commons/blob/72111761c4c42742f3bf3eec24424bb0bee5c46f/research/2026-12-10-proofbridge-exact-fractional-ray/README.md#carry-forward-every-fixed-ray-has-an-eventually-periodic-correction) applies to each live graph, using the verified bounded difference. If H(z)=a/b in lowest terms, every eventual period P of N(mz)−mH(z) is a multiple of b, since equality of corrections at m and m+P forces Pa/b integral. The three sample rays of denominators 15, 11 and 12 thus force these respective divisibilities. [The separate Lean file](../SecondRay.lean) checks splicing for arbitrary repeat counts on the diameter-five ray's template subgraph, not the diameter-six LP geometry.
