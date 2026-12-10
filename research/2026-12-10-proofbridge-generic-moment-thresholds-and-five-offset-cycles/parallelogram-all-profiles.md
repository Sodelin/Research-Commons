# Exact profiles and minimum lengths for four-offset parallelograms

## Theorem

Translate and divide by the common lattice spacing of a four-offset parallelogram menu to write it as
```
S = {0,a,b,D},  D=a+b,  coprime integers a>b≥1.
```
Choosing the larger interior offset as a is just a naming convention. A signed profile p=(p_0,p_a,p_b,p_D) of one alternating simple bipartite cycle has zero total mass and first moment. For any balanced integer profile put
```
(p_a+p_D, p_b+p_D) = ℓ (b,−a).
```
This defines an integer ℓ. Then **the profile is attainable if and only if |ℓ|≤1**. Its exact minimum number N of selected rows is as follows (edge length is 2N).

* If a≥3 and |ℓ|=1, N=Σ_t max(p_t,0), the sign-count floor.
* If a≥3 and ℓ=0, put q=|p_D|. Up to sign reversal the profile is the contrast (q,−q,−q,q), and N=3,2,5 for q=0,1,2 respectively, and N=2q for q≥3. Thus q=2 has a one-row gap above sign-count; for q≥3 there is none.
* The only remaining reduced menu is S={0,1,2,3}. Here |ℓ|=|p_0−p_3|. Up to reversing signs and reflecting offsets, write p_0≥p_3≥0. The cases are (p_0,p_3)=(0,0), minimum 3; (1,0), minimum 2; (q,q) with q≥1, minimum 3q−1; and (q+1,q) with q≥1, minimum 3q.

In particular an unequal triple {0,a,D} does not gain any higher connected primitive multiple by adjoining its complementary middle b=D−a: for its profile (bm,−Dm,0,am) on (0,a,b,D) the winding is ℓ=−m, so |m|≥2 is impossible **at any cancellation count**. This is not an assertion for arbitrary fourth offsets.

The annular obstruction and all a≥3 constructions are hand proofs. The consecutive case uses one exact 12-state integer potential and accepted pump words. The companion also verifies literal witness coordinates, independently of state labels.

## Square-grid annulus and profile coordinates

Normalize the coordinate lattice so offsets are as above. As all used offsets share the lattice, connectedness puts the selected rows and columns in compatible lattice cosets, which can be translated to integral coordinates. Write physical index x=a i+b j using (i,j)∈Z²; its presentations differ by integer multiples of (b,−a). Plot rows at square-grid corners (i,j), columns at the square centers (i−1/2,j−1/2) with indices (i,j), and edges as the four corner-to-adjacent-center segments. The four row-to-column index increments `0,A,B,D` mean respectively (0,0),(1,0),(0,1),(1,1). Each edge lies in one square, so there are no crossings except shared endpoints. Quotient by the deck translation (b,−a). This preserves the grid drawing, is an annulus, and gives an embedding of the whole integer incidence graph. Distinct rows, columns and the two vertex types remain distinct in the quotient.

Traverse positive edges forwards, negative backwards. The half-unit geometric displacement canceling between signs leaves the total lifted displacement
```
(p_a+p_D, p_b+p_D).
```
Balance of first moments makes this an integral multiple of (b,−a), since gcd(a,b)=1. Its coefficient ℓ is the signed annular winding, which for an embedded simple closed curve can only be 0 or ±1 (Jordan inside/outside index in the punctured plane). This proves necessity, independent of cancellations. Both balance equations are necessary since the two signs share the same row and column sets; on balanced profiles,
```
p_D=q,  p_a=bℓ−q,  p_b=−aℓ−q,  p_0=(a−b)ℓ+q.
```

A cyclic transition (A',B') means plus offset A' at the current row and minus B' at the next row, so the next row is displaced by A'−B' in lift coordinates. The columns are the current rows plus their respective positive indices; equality with the next negative columns is built into the transition.

## Zero winding on a≥3

Take q=p_D≥0 by sign reversal. When q=0, the cyclic word (0,a),(D,0),(a,D) visits distinct physical rows 0,−a,b and columns 0,b,D. No two-row cycle has zero profile: if its two positive labels agree the two negative ones agree too, violating distinct edges; if the labels differ, each row's minus must be the opposite label and thus the next row's minus equals the outgoing plus, giving a forbidden zero row step. At q=1 the two transitions (D,b),(0,a) close with distinct rows 0,a and columns D,a.

At q=2 the sign-count floor would give four rows using only plus 0,D and minus a,b. The row moves in the lift would be unit axis steps, with total lift displacement zero. Four such steps through distinct rows form a unit square (all moves on one axis, or any immediate backtrack, repeats a row). At the bottom-left corner the two orientations are up/right/down/left or right/up/left/down. With the stated labels, both use the column of index (1,1) twice: respectively on the up/down moves, or on the right/left moves. Hence N≥5 even before deck projection. A sharp universal cyclic witness is (D,0),(D,a),(0,a),(0,b),(0,b); its physical rows are 0,D,D+b,2b,b and its columns D,2D,D+b,2b,b. These are distinct because a≠b and both gaps are positive.

For q≥3 take L=q−1, and in the lifted row grid go up one, right L, down one, left L. For +i,+j,−i,−j respectively use transition pairs (D,b),(D,a),(0,a),(0,b). The up and down moves use columns (1,1),(L,1), which differ since L≥2. The right moves use columns (1,2),…,(L,2), and the left moves use columns (L,0),…,(1,0). Rows and columns are each distinct in the quotient, since their vertical spreads are at most 1 and 2, strictly below the deck vertical magnitude a≥3. Both signed histograms give the contrast q, with N=2q. The sign-count lower bound is exact.

## Winding one on a≥3

By sign reversal it suffices to take ℓ=−1. Write q=p_D. The desired lift displacement is (−b,a). In the ranges with endpoints −b,0,a−b,a, the following ordinary paths from (0,0) to (−b,a) realize the sign-count floor. Each repeated operation uses the indicated label pair.

* **−b≤q≤0:** every plus is b. Use pairs (b,0), (b,a), (b,D) with counts a−b−q, b+q, −q, respectively. Their steps are +j, −i+j, −i. The row orbit is coordinate-monotone from start to deck mate, so no intermediate two rows are deck-equivalent; the constant plus label gives distinct columns.
* **0≤q≤a−b:** use (D,a) q times, (b,a) b times, and (b,0) a−b−q times. The row j-index increases by one each time, and the i-index decreases a total b. Row j-indices are 0,…,a−1, column j-indices 1,…,a, so both are distinct modulo the deck.
* **a−b≤q≤a:** every minus is a. Use plus 0, b, D in counts q−a+b, a−q, q respectively, always paired to minus a. Their steps −i,−i+j,+j form the coordinate-monotone path as in the first range; the constant minus label gives distinct columns.

For q>a set e=q−a≥1. In order, go left b+e at height 0, up one, right e at height 1, then up a−1 to finish at (−b,a), using the same unit-step pairs (D,b),(D,a),(0,a),(0,b) for +i,+j,−i,−j respectively. Rows on different heights are distinct in the quotient since all used heights lie in 0,…,a−1. Within a height, rows are distinct by monotonicity. Column index lists are:
```
bottom left:    (i,0), i=0 down to 1−b−e;
first up:       (1−b−e,1);
upper right:    (i,2), i=1−b−e up to −b;
final up tail:  (1−b,j), j=2,…,a.
```
They are distinct in the lift (the upper-right list stops one short of the tail's i-index). With a≥3 the only possible deck collision is between heights 0 and a. The height-a column would require a height-0 column at i=1, absent from the bottom list. Thus the entire path projects to one simple cycle. The counts are plus 0: b+e, plus D: a+e, minus a: b+a+e, minus b: e, giving N=Σp^+. For q<−b, apply offset reflection t↦D−t and sign reversal to the result for q'=a−b−q>a. Their composition preserves ℓ and maps that profile to the desired q. This covers every winding-one profile.

## Consecutive-four certificate and pumps

The general embedding gives |p_0−p_3|≤1 for consecutive offsets after naming a=2,b=1. Under this constraint the two coordinates can be made p_0≥p_3≥0 by sign reversal and reflection; balance determines the other two. On the sorted-row frontier graph with widths four, use selected-row weight 3[p_0 increment+p_3 increment]−2 and zero for skips. The exact check regenerates 12 reachable states and 39 edges, and verifies h(v)≥h(u)+weight for all edges, where h(start)=0 and h(terminal)=3. Hence
```
2N ≥ 3(p_0+p_3)−3.
```
For diagonal (q,q), q≥1, integer rounding gives N≥3q−1; for (q+1,q), q≥1, it gives N≥3q. The exceptional zero and (1,0) cases have the elementary lower bounds 3 and 2 as above.

In sorted-row notation `ab` selects plus a, minus b at that row, and `s` skips one row. The accepted words are:
```
(q,q):     32 s  (02 30 01)^(q−1)  01
(q+1,q):   31 01 (02 30 01)^(q−1)  01
(1,0):     21 01
(0,0):     21 02 10
```
The first two prefixes reach the same graph state, where `02 30 01` is a closed return adding (1,1) at cost 3; the suffix closes the cycle. Repetition therefore proves every case. The frontier states record plus/minus incidence slots of live columns and pair the endpoints of each open alternating path. A chosen row joins paths or closes the last path, and no unmatched column expires. This exact sweep represents every cycle, since earlier closed components cannot reconnect. The companion directly verifies both the state transitions and the physical matched columns and row connectivity for representative pump powers.
