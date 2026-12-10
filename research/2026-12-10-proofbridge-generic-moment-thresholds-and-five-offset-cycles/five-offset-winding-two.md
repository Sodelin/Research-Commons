# A paired-crossing lower bound and sharp infinite family on five offsets

## Statement

Normalize to the five distinct integer offsets
```
S={0,a,b,D,T},   D=a+b, T=a+2b,   gcd(a,b)=1,  a,b≥1,  a≠b.
```
A common affine offset shift and positive lattice scaling give the same result. Let p be a balanced signed profile at these five offsets. Put s(p)=Σ_t max(p_t,0). Define the integer winding coefficient ℓ by
```
(p_a+p_D+p_T, p_b+p_D+2p_T)=ℓ (b,−a).
```
It is integral by the balance of first moments. If a single simple alternating cycle realizes p with N rows and canceled pair counts c_t at each offset, then
```
|ℓ|−1 ≤ min(|p_a|+2c_a, |p_T|+2c_T).
```
In particular
```
N ≥ s(p) + max(0,ceil((|ℓ|−1−|p_a|)/2))
          + max(0,ceil((|ℓ|−1−|p_T|)/2)).
```
This is an all-length five-offset lower bound with **two independently charged canceled labels**. It need not be sharp for general profiles.

For every coprime a≥3, b≥1, a≠b, equality holds at profile
```
p=(2a,0,−2D,2b,0)     in order (0,a,b,D,T):
least N = 2D+2.
```
Here the sign-count floor 2D is short by two; one pair is needed at each of a and T. Sign reversal gives the opposite profile as well. More generally, on (a m,0,−D m,b m,0) for m≥1, the inequality gives N≥D m+2ceil((m−1)/2); no universal equality or all-m classification is claimed in this packet.

## Paired crossing in a square-grid annulus

Connectedness puts all selected row and column layers in one compatible lattice coset, which can be translated to integer layers. Represent the layer x as a i+b j, with integer chart (i,j); presentations differ by deck shifts v=(b,−a), which yield an annulus on quotienting the covering plane. Embed a row at (i,j) and a column indexed by (i,j) at its square center (i−1/2,j−1/2). The four base offsets 0,a,b,D connect a corner to its four adjacent square centers, giving an embedded annular graph. Each row-to-column index increment is 0, (1,0), (0,1), (1,1), respectively. The fifth offset T has increment (1,2); draw it straight from row(i,j) to the center (i+1/2,j+3/2).

This added edge crosses exactly one base edge: offset a from row(i,j+1) to the center (i+1/2,j+1/2). Indeed, translate (i,j) to the origin. The fifth edge follows y=3x from (0,0) to (1/2,3/2), passing through the interior of just the two unit squares stacked above the starting corner. In the first square it crosses only the center-to-top-left diagonal y=1−x at (1/4,3/4). In the second square it enters directly to the center, not crossing any of the other corner rays except at that incident center. No nonincident graph vertex is hit. Other T edges are parallel; if two are collinear their starting points differ by a nonzero integer multiple of (1,3), more than the segment length, so even these do not meet. The correspondence between a T edge and its uniquely crossed a edge is a bijection (shift the starting row by (0,1)); everything is deck-equivariant and remains valid on the annulus.

Orient a selected cycle with positive edges row-to-column and negative edges reversed. The `−(1/2,1/2)` offsets of square centers cancel between the signs, so its lifted index displacement is (p_a+p_D+p_T,p_b+p_D+2p_T). Its annular degree is ℓ. The original graph cycle is simple, and therefore its drawing's only double points are selected pairs of T and a edges. By the bijection the number C of those double points is at most the smaller of the selected counts of those two edge labels. The selected count at label x is |p_x|+2c_x.

Split an oriented immersed curve at a self-double point into the two oriented closed pieces; smooth their corners in a small disk, preserving the sum of their winding numbers. Iterate at most C times. Each resulting embedded curve in the annulus has winding 0 or ±1 by Jordan, even if different resulting components still intersect each other. Thus |ℓ|≤C+1. Together with the label crossing count this proves the first inequality. Since N=s(p)+Σc_t, the two necessary lower bounds on c_a and c_T add. For the target (a m,0,−Dm,b m,0) the displacement is m(b,−a) and the two selected labels are absent from the profile.

## Sharp winding-two witness for all a≥3

A transition (A,B) matches plus offset A at one row to minus B at its next row, so its row increment is A−B, also in the grid lift. Starting at row (0,0) take this cyclic word:
```
(0,a)  (0,b)^a  (T,b)  (D,b)^b  (a,b)  (0,b)^(a−2)  (D,b)^b  (0,T).
```
The superscripts are numbers of repetitions. Its final lift row is (2b,−2a)=2v, so the physical row returns to 0. The selected row representatives, grouping the ordinary runs and translating the last two groups by −v, are
```
{(0,0)};
{(−1,j): −a≤j≤0};
{(i,1−a): 0≤i≤b};
{(1,j): 2−a≤j≤0};
{(i,2−a): 2≤i≤b+1}.
```
In the final group the shared endpoint (1,2−a) is counted in the preceding group. The displayed sets are disjoint, and their vertical range is [−a,0]. The only possible nontrivial deck coincidence compares the unique height−a row (−1,−a) to height zero. Its translated representative (−1−b,0) is not in the list, so all rows are distinct in the quotient.

Subtract the index increment (0,1) of offset b from the columns. All negative columns then equal their rows except the two exceptional minus destinations. At row (−1,0) the minus-a replacement is (0,−1), which is not among the rows even modulo v (its height admits no second representative in [−a,0], and a≥3 excludes the possible middle-strip equality). At the closing row 2v, the minus-T replacement is congruent to (1,1); its only representative in [−a,0] is (b+1,1−a), beyond the end of the third row group. The two exceptional replacements are distinct modulo v. Thus columns are distinct as well, and the given transitions match them in the required cyclic order.

The plus endpoint counts are 2a at 0 and 2b at D, and the ordinary minus b count is 2D; each of a and T appears once per sign. The word length is 2D+2, so it realizes the profile. The paired-crossing lower bound at ℓ=2 forces at least one pair per label a,T, hence equality.

The executable replay checks the local straight-segment drawing and literal witnesses across finitely many coprime gaps. The annular drawing, winding split and interval formulas prove the universal statements above. No Lean claim is made.
