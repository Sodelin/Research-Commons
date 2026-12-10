# Exact all-winding ray for the five-offset menu 0,1,6,7,8

For the complete menu S={0,1,6,7,8} and signed profile (6m,−7m,0,m,0), m≥1, the exact minimum number of selected rows is
```
N = ceil((17m−3)/2).
```
The edge length is 2N. This adds a fourth distinct sparse menu to the preceding a=3,4,5 ray family; it concerns no larger menu or other profiles. In particular the winding-four minimum is 33 rows, winding five needs 41, and every higher term follows by a gain-two row-cost-17 pump.

## Lower bound

The standalone exact replay regenerates the full live-column sweep frontier, with 25,650 reachable states and 96,997 directed transitions. For the labels in sorted-offset order take integer q=(0,0,14,17,19), selected-row scale 2. A selected row with positive label A and negative label B has weight q[A]−q[B]−2; an unselected row has weight zero. The replay finds integer h with h(start)=0 and h(terminal)=3, then separately verifies h(v)≥h(u)+weight on every generated edge. Telescoping gives 2N≥17m−3.

The sweep records the positive and negative incidence slots of each live column and the pairings of open path endpoints. At each selected row it uses two distinct allowed offsets at free slots and starts, extends or joins alternating paths. If the paths instead close a component, it must be the final still-open component and the walk terminates. A shifted-out column cannot have only one used sign. Thus all accepted walks give single simple cycles and every simple cycle has such a walk. No floating solver or optimization claim is needed for the lower bound.

## Upper bound

Words here list increasing row positions; AB is plus offset A and minus offset B for that row, s skips one row. The seeds are:
```
m=1:  71 01 01 01 01 01 01
m=2:  71 01 01 01 01 06 71 s s s s 08 61 s s s s 81 s 01 01 01 01 01 01
```
They use 7 and 16 selected rows. After their common prefix `71 01` insert any number of copies of
```
01 01 01 06 81 61 01 01 06 01 01 71 s s 01 01 08 61 s s s s 71 s
```
at the same sweep state. Each is an exact closed return, with full profile increment (12,−14,0,2,0) and 17 selected rows. The graph and exact histogram replay prove the seeds and return, and arbitrary repetition preserves an accepted single cycle. This attains the lower bound on both parity classes.

The companion also checks physical row/column pairing and orbit connectivity independently for m=1,…,96. The sweep interpretation and arbitrary repetitions are hand proofs, not a claim of full Lean verification.
