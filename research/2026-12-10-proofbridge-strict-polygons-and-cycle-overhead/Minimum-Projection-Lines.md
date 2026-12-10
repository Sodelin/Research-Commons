# Minimum projection support and forced hull structure of finite switches

Nolan Downard and Dot, December 10, 2026. Hand results for finite signed atomic switches, related to [Gardner Problem 2.8](https://faculty.gardner.wwu.edu/Update%20Version%203_0.pdf#page=6). A switch is a finite nonzero signed atomic measure with zero pushforward in each of \(m\) prescribed distinct parallel views. Combine coincident centers first and omit zero atoms. Write F for positive and G for negative centers. It is **convex-separated** when \(G\cap\operatorname{conv}(F)=\varnothing\): the positive centers may lie strictly in a convex target and the negative centers strictly outside. No conclusion here rules out all weighted \(6{:}6\) switches or arbitrary measurable competitors.

## At least m occupied lines per measured direction, and sharpness without convex separation

Choose a measured normal-coordinate form \(x\). Suppose only \(r\) parallel lines \(x=a_1,\ldots,x=a_r\) are occupied, ordered by \(a_1<\cdots<a_r\). Let \(L_j(z)=\sum_y c_{jy}e^{zy}\) be the finite signed Laplace sum for row \(j\). Each other normal form can be scaled to \(y+s_i x\); the \(s_i\) are distinct. Vanishing of that projection gives
\[
\sum_j e^{z s_i a_j}L_j(z)=0
\]
for all real \(z\). If \(r\le m-1\), take \(r\) other forms and order their slopes. In the square exponential determinant the rearrangement-maximizing permutation is unique: it pairs the ordered slopes and ordered levels in the same order. Indeed every inversion costs a strictly positive product of gaps. Hence the determinant is nonzero for all sufficiently large positive \(z\). All \(L_j(z)\) then vanish there; a nonzero finite signed sum of distinct real exponentials cannot do that, as its largest exponent dominates at \(+\infty\). This contradicts nonzero support. For \(m=1\) the bound is automatic.

The line count is sharp for the signed-switch class, not necessarily for convex-separated switches. Choose any \(m\) distinct levels and use the signed cofactors of the \((m-1)\)-by-\(m\) exponential matrix as \(L_j\). Each cofactor is a finite exponential sum and is nonzero by the same strict rearrangement argument. The cofactor vector cancels all transverse rows identically, by expanding a determinant with a repeated row. Multiplying all cofactors by one common \(e^{bz}-1\) with \(b\ne0\) also gives zero mass within every chosen grouping line, without losing transverse cancellation or any occupied line. Assign each exponential term's coefficient to its height; combine identical heights. A finite projection sum whose exponential transform vanishes is zero by the same dominance argument. Thus there is a genuine finite signed switch on the prescribed \(m\) levels for every menu. For \(m\ge3\) the common multiplier is not needed: the cofactor at \(z=0\) is a determinant of an all-ones matrix of size at least two. The [symbolic integer example](minimum-projection-lines.js) replays the cofactor construction on four selected levels for Gardner's normalized menu. It is not a new convex-separated instance.

## Extreme geometry and weights when the line count is minimal

Suppose \(m\ge2\) and an existing switch has exactly \(m\) occupied rows. Sort the other forms' slopes \(s_1<\cdots<s_{m-1}\). The transverse matrix has rank \(m-1\) for all sufficiently large \(|z|\), since each cofactor has a unique maximal and minimal exponent. Thus the ratios \(L_{j+1}(z)/L_j(z)\) are the ratios of the corresponding signed cofactors at both tails. Each row's top and bottom centers are distinct, as its signed total mass is zero.

Denote the upper and lower row heights by \(b_j^+\) and \(b_j^-\). At \(+\infty\), the cofactor omitting level \(a_j\) pairs the remaining levels with the slopes in increasing order; at \(-\infty\) it pairs them in reverse. Comparing the adjacent omitted-column determinants gives
\[
\frac{b_{j+1}^+-b_j^+}{a_{j+1}-a_j}=-s_j,\qquad
\frac{b_{j+1}^--b_j^-}{a_{j+1}-a_j}=-s_{m-j}
\quad(1\le j<m).
\]
The single leading determinant term at either tail has coefficient \(+1\) or \(-1\), with the same permutation parity for every omission at that tail. Consecutive signed cofactors therefore have dominant amplitude ratio \(-1\) after dividing out the exponential. In particular **upper extreme signs alternate, all upper extreme weights equal one common \(w^+\), lower extreme signs alternate, and all lower extreme weights equal one common \(w^-\)**.

The top chain is strictly concave and the bottom chain strictly convex (linear chains when \(m=2\)). Together with the two end vertical edges they form the hull, whose \(2m\) vertices are exactly the row extrema. In the convex-separated case the top and bottom sign phase must be opposite: if the phases matched, some row would have F at both extremes, putting any G center of that row in the segment between these F centers. Hence all hull edges join opposite signs. The \(m-1\) transverse directions occur as upper/lower edge directions in opposite orders. This is a forced geometric and cross-pairing condition for minimum-line switches, not a claim that the hull is a \(U\)-polygon: interior atoms may still be necessary partners on lines through hull vertices.

## Concrete 6:6 restrictions for four views

Every view of a weighted \(6{:}6\) switch has four, five, or six projected blocks. On either sign, the complementary cofiber graph has top eigenvalue at least three and is connected, so has at least eight edges on six vertices; this is the hand \(n=6\) case of the earlier complementary-graph bound. Thus each sign has at most seven cofiber pairs across all views. Four views each having four blocks would use at least eight such pairs on each sign: a block of size \(d\) consumes \({d\choose2}\ge d-1\). Consequently one can normalize at least one major view to five or six blocks. Six is the all-singleton matching; five means either one \(2{:}2\) block with four \(1{:}1\) blocks or one each of \(2{:}1\) and \(1{:}2\) with three \(1{:}1\) blocks.

If a convex-separated \(6{:}6\) switch has a four-block view, the hull in that view has four extreme vertices of each sign and hence exactly two interior centers of each sign remain *among all the rows*. The extreme weights refine the block classification:

- If some row is \(1{:}1\), its signed total mass forces \(w^+=w^-\), and interior masses cancel within every row. A row with any interiors then needs at least one of each sign among them. The only types are one \(3{:}3\) block and three \(1{:}1\) blocks, or two \(2{:}2\) blocks and two \(1{:}1\) blocks.
- Otherwise all four rows have one interior center, since only four interiors exist. Row balance forces \(w^+\ne w^-\). Every interior weight is \(|w^+-w^-|\) and its sign is opposite to that row's heavier extreme. Because the heavier extreme is always on the same chain, the four row types alternate \(2{:}1,1{:}2,2{:}1,1{:}2\), or in the reverse phase.

These are geometric necessary conditions for the weighted six-center problem. They do not discard the balanced four-block types or the alternating fully unbalanced type by themselves.
