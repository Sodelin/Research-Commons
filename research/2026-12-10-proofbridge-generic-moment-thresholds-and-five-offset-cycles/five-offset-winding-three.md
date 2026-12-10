# Winding three in the paired-crossing five-offset menu

Use the normalized five-offset menu `{0,a,b,D,T}`, with D=a+b, T=a+2b, coprime positive a,b and distinct a,b. For signed profile (3a,0,−3D,3b,0) in this order, **two canceled pairs do not suffice**, for any such a,b. When a≥5 there is a three-extra realization and hence the exact minimum is N=3D+3. The lower proof depends on the [paired-crossing annular drawing](five-offset-winding-two.md) (one T edge crosses the a edge with source one step above it); this note does not assert a full profile classification.

## Excluding two extras

The given profile has annular winding +3. The paired-crossing bound makes c_a≥1 and c_T≥1, hence if k=2 these are the only two cancellation pairs. The only selected exceptional edges are thus plus and minus a and plus and minus T. At least two crossings are needed for winding three, and each T crosses at most one a, so both T edges are crossed, by distinct a edges. Oriented smoothing of both crossings must give three components, each a simple essential curve of winding +1: at most three are possible after two splittings, and their total winding is +3. In particular both smoothings split rather than merge; their two output arcs are in different final components.

Use row indices R(i,j) and column indices C(i,j), with column center plotted at (i−1/2,j−1/2). A crossing pairs the T edge from R(i,j) to C(i+1,j+2) with the a edge from R(i,j+1) to C(i+1,j+1). There are two cases.

**The crossings both pair same signs.** The plus-plus smoothing replaces those two positive edges by two plus D edges; the minus-minus smoothing similarly replaces both by minus D. In each case the replacement is homotopic to the smoothed arc relative to its endpoints in the cover, so it has the same lift displacement. So the smoothed cycles use only the triple 0,b,D, with exactly two negative D incidences overall, attached at the two adjacent rows of the minus-minus crossing. They lie in distinct final components, hence each such component has just one minus D. At its row the positive edge cannot also have offset D, because those two coincident incidences would exhaust that row and column and form a contractible two-edge component. The positive edge is therefore 0. Its successor cannot have minus D (the unique such row in this component is the current row, which cannot follow along the nonzero transition), so the successor has minus b. Thus the component containing the upper of the two neighboring minus-D rows also contains the lower row, by the row step −b or lift step (0,−1). This contradicts separation of the two components.

**The crossings both pair opposite signs.** One smoothing produces upward row-row and column-column arcs, and the other produces downward counterparts. In particular the upward pair is R(i,j)→R(i,j+1) and C(i+1,j+1)→C(i+1,j+2), from the crossing of plus T with minus a. Consider the upward row-row arc. If the single downward row-row arc is incident as its continuation or predecessor, it must link the same two row indices in reverse, forming a contractible component. Otherwise the incoming edge at R(i,j) and the outgoing edge at R(i,j+1) are ordinary. The sole ordinary negative label is b, so the first of those edges comes from C(i,j+1). If the outgoing label at the top row is 0, it returns to that same column, closing a contractible triangle in the lift. If its label is D, it ends at C(i+1,j+2), whose incoming edge is already the upward column-column arc, impossible since smoothing preserves one incoming and one outgoing incidence per vertex. These are the only two positive labels remaining. Each possibility contradicts three essential components.

Thus k=2 is impossible. The proof uses the two available signs of each of a and T; no fixed-radius or length search is needed.

## A sharp three-extra witness when a≥5

A transition (A,B) uses plus A at the current row and minus B at the next row. Starting at the origin, take the following cyclic word:
```
(0,a) (0,b)^(a−1) (D,b)^b (T,b) (D,b)^b (0,b)^(a−3)
(a,b) (0,b) (D,b)^b (0,b)^(a−3)
(0,T) (0,a) (0,b)^2 (a,b) (0,b).
```
There are 3b ordinary plus-D steps, 3a plus-0 steps, and a,T occur twice and once respectively per sign. The ordinary minus counts are 3D copies of b. Thus the row count is 3D+3 and the profile is correct if the incidence path is simple.

The lift stops at 3(b,−a), which projects back to its start. Use a canonical row representative with height j in [1−a,0]; any two different such representatives are different physical rows. Within this strip, the rows in traversal order are the following sets; each is listed without duplicating previously listed adjacent run endpoints:
```
{(0,0)};
{(−1,j): 1−a≤j≤0};
{(i,1−a): 0≤i≤b−1};
{(i,2−a): b≤i≤2b};
{(2b,1−a)};
{(b,j): 5−a≤j≤0};
{(b+1,4−a)};
{(i,3−a): b+1≤i≤2b+1};
{(2b+1,1−a),(2b+1,2−a)};
{(b+1,j): 6−a≤j≤0}       (empty when a=5);
{(b,4−a)};
{(b−1,j): 2−a≤j≤4−a};
{(b,1−a)}.
```
These formulas come from taking increments D−b=(1,0), −b=(0,−1), T−b=(1,1), a−b=(1,−1), −a=(−1,0) and −T=(−1,−2), then adding or subtracting the deck translation to bring each height into the strip. The sets are disjoint: at heights 1−a,2−a,3−a the horizontal intervals and isolated entries shown are disjoint; the two upper runs at i=b and i=b+1 start strictly above the isolated entries in those respective columns. The leftmost column i=−1 is different from all others, and the origin is not in the late i=b−1 column because a≥5.

After shifting columns by −b, ordinary negative columns equal their rows. The three changed negative destinations are (−1,0),(b,4−a),(b−1,4−a), with replacement columns (0,−1),(b+1,5−a),(b,3−a) respectively, in the same canonical strip. They are distinct. The latter two are explicit gaps in the table. The column (0,−1) is absent unless a=5 and b=1, when it is precisely the other deleted negative column at (b−1,4−a); it is still available. Thus all shifted columns, and therefore all columns of the cycle, are distinct. This proves the three-extra upper bound with no restriction on the other gap beyond the stated coprimality and distinctness.

Both arguments are hand proofs. The companion checks literal rows, columns, counts and closure on a finite set of coprime gaps; that does not substitute for the annular saturation argument.
