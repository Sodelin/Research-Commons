# Four-row obstruction for weighted six-versus-six planar switches

Nolan Downard and Dot, December 10, 2026. Follow-up to [the minimum-line and finite-mass reductions](https://github.com/Sodelin/Research-Commons/blob/feac017029e6da4fb5e662f8bcf5d78efc9ba6f0/research/2026-12-10-proofbridge-strict-polygons-and-cycle-overhead/Minimum-Projection-Lines.md).

**Claim.** Let a signed planar atomic measure have precisely six distinct positive centers and six distinct negative centers, with all twelve centers distinct and all their masses strictly positive in absolute value. Suppose four different unoriented linear projection directions annihilate the measure exactly. If the convex hull of one sign excludes every center of the opposite sign, then **each measured direction occupies at least five distinct projection lines**. The result is for atomic centers and arbitrary positive weights; it does not assert uniqueness against arbitrary measurable competitors. Two branches below are hand proofs; the remaining bounded branch uses an exact Python/SymPy replay, not Lean.

## Four-row form

Use scale, affine coordinates and translations to write the four projections as \(x\) and \(y+s x\) for the ordered transverse slopes \(s=0,1,t\), \(t>1\). This transverse ordering is not an unordered cross-ratio normalization; the proof covers the entire interval \(t>1\).

The standard minimum-line argument is included for scope. If one projection has \(r<4\) occupied lines \(x=x_j\), take \(r\) of the three remaining distinct forms \(y+s_i x\). The signed row Laplace transforms \(L_j(z)\) obey the homogeneous linear system \(\sum_j e^{z s_i x_j}L_j(z)=0\). For real \(z\) sufficiently large, the determinant has a unique maximal-exponent term by the strict rearrangement inequality on the two strictly ordered lists. The matrix is invertible there, which would force every signed row Laplace transform to vanish identically, impossible for a nonempty finite set of distinct heights. Thus every projected direction has at least four lines.

Assume some direction has exactly four. The upper and lower chain each have four vertices, indexed from left to right. Their slopes and extreme weights follow from the same Laplace argument: the \(3\times4\) matrix with entries \(e^{z s_i x_j}\) has rank three for sufficiently large \(|z|\), and its kernel is the vector of signed column cofactors. For \(z\to+\infty\) each cofactor has a unique highest exponent by ordered rearrangement; for \(z\to-\infty\) each has a unique lowest exponent by reversed rearrangement. The top signed atom on a row is the leading term in that row Laplace transform at \(+\infty\), and the bottom atom is the leading term at \(-\infty\). Consecutive cofactors obtained by deleting columns \(j,j+1\) replace \(x_{j+1}\) by \(x_j\) at the same index in the sorted list. Taking the ratio gives upper consecutive slopes \(-s_0,-s_1,-s_2\) and lower slopes \(-s_2,-s_1,-s_0\). The signed cofactor leading coefficients alternate in the deleted index, with magnitude one. Consequently the upper signs alternate and all upper magnitudes have one common value; the lower signs alternate and their magnitudes have one common value. The two phases must be opposite: if the same, some row would have both extremes from the sign with the separating convex hull, while balance on that row puts an opposite atom between them. Each row contains both signs and its upper and lower heights differ. Strict monotonicity of the consecutive slopes makes the upper chain strictly concave and the lower chain strictly convex.

Name the top-left sign \(F\), whether or not it is the sign with the separating convex hull. Put \(x=(0,a,a+b,L)\) where \(L=a+b+c\) and \(a,b,c>0\); the upper and lower heights are
\[
U=(H,H,H-b,H-b-tc),\qquad Q=(0,-ta,-ta-b,-ta-b).
\]
The signs are \(F,G,F,G\) for \(U\) and \(G,F,G,F\) for \(Q\). In each transverse view, the two parallel support edges give isolated, already balanced pairs. The upper pairs are \((U_0,U_1),(U_1,U_2),(U_2,U_3)\) at \(s=0,1,t\); the lower pairs are \((Q_2,Q_3),(Q_1,Q_2),(Q_0,Q_1)\). Each support edge connects consecutive \(x\)-levels. If a third point lay on its supporting line, it would have to be on the edge itself, on an intermediate \(x\)-level; there is none. This justification includes possible nonextreme atoms on either outer vertical boundary.

There are four nonextreme atoms, two of each sign. If the two chain weights differ, every row needs a nonextreme atom to balance, so it contains exactly one, with weight the difference. Otherwise each row's nonextreme atoms have zero net mass, so they either all occupy one row (3:3 plus three 1:1 rows), or divide as opposite equal-mass pairs on two rows (two 2:2 and two 1:1 rows).

## Unequal upper and lower weights: hand exclusion

Write the heavier chain weight \(A=B+C\), with \(B\) the lighter chain weight and \(C\) the positive difference. There are two opposite heavy centers of weight \(A\) for any chosen heavy center, and two opposite row-pairs of lights, each pair comprising the \(B\) and \(C\) weights on a single row. The anchor row through the chosen heavy center already uses its own opposite \(B,C\) row-pair; none of that opposite pair can lie with it in another view, because two distinct centers can share at most one projection line. In the three transverse directions it must meet opposite sets of total mass at least \(A\). These sets are disjoint. Two remaining opposite heavy centers cannot cover three sets, so a set without a heavy center must contain both of the other \(B,C\) pair. Those lights would then share a transverse line after already sharing their anchor row, impossible. This reasoning also applies when \(B=C\).

## Balanced 3:3 row: hand exclusion

Delete the two support pairs in any transverse view. The four nonextreme atoms on their common row \(x=x_r\) project to four distinct fibers, and each must meet an opposite hull atom. The four remaining hull atoms, two of either sign, are all consumed in these four fibers. Each fiber is precisely one nonextreme atom and one opposite hull atom.

At \(s=0\) the two nonextreme \(F\) atoms match the \(G\)-values \(\{U_3,Q_0\}\), and at \(s=1\) they match \(\{U_3+L,Q_0\}\). Each of the two projected values adds \(x_r\) going from the first view to the second. Sum and absolute-difference equality give \(2x_r=L\) and \(H-b-tc=-L/2\). For the two nonextreme \(G\) atoms, the corresponding \(F\)-pairs are \(\{U_2,Q_1\}\) and \(\{U_0,Q_3+L\}\). Their signed differences \(D=H-b+ta\) and \(E=H+ta+b-L\) must have equal absolute value. The equality \(D=E\) would give \(2b=L\), incompatible with \(a,b,c>0\) and \(x_r=L/2\) being one of \(a,a+b\). Hence \(D=-E\) gives \(H+ta=L/2\). Combining yields \(b+t(a+c)=L=a+b+c\), impossible at \(t>1\).

## Balanced two 2:2 rows: exact finite exclusion across all real \(t>1\)

Let \(h>0\) be the common hull-atom weight and \(u,v>0\) the two equal within-row opposite-pair weights. In any transverse block, the signed mass equation is \(Ah+Bu+Cv=0\), with \(|A|\le3\) and \(B,C\in\{-1,0,1\}\). The bound follows because at most one point per \(x\)-row is allowed in a transverse block and a balanced block has both signs. Each of the coefficient columns \(B,C\) occurs nontrivially in every transverse view (opposite atoms on the same \(x\)-row project differently). The collective equation matrix has rank at most two because of the given positive vector, and cannot have rank one: rank one would fix the sign of \(B/C\) whenever either is nonzero, with both then nonzero. The positive nonextreme atom from the \(u\)-pair would consequently have to meet the same labeled atom from the \(v\)-pair in all transverse views, impossible for distinct atoms. Rank is thus two, and a cross product of independent integer rows gives a positive integer weight representative, with \(h\le2\), \(u,v\le6\) by the coefficient bounds. Removing its common divisor preserves these bounds.

Order the two populated interior row indices \(p<q\). The twelve labels are upper 0 through 3, lower 4 through 7, and the \(F,G\) pair in row \(p\) then the \(F,G\) pair in row \(q\) at 8 through 11. There are six row choices and 63 primitive mass candidates per row choice, hence 378 possibilities. In each transverse view, remove the two forced support pairs and enumerate all partitions of the remaining eight labels into two through four blocks with zero total signed mass and at most one label per \(x\)-row. Two through four is exhaustive by the minimum of four lines, the two deleted pairs, and the minimum of two labels per remaining block. Add back the known support pairs when requiring every unordered pair of labels to occur in at most one view. The replay enumerates partitions by processing labels in fixed order and placing each in one existing block or one new block, hence no omissions, without using convex separation in the partition pass. It obtains 912 total marginal partitions, 153 compatible first-two-view pairs, and 78 compatible triples, all distinct. The equalities defining a selected partition are necessary. Enforcing inequivalence of different blocks is not needed to exclude a system; the algebra intentionally permits them to coalesce.

For each triple build the rational-polynomial homogeneous system in
\[
z=(a,b,c,H,z_0,z_1,z_2,z_3),
\]
where \(z_0,z_1\) are the heights in row \(p\), and \(z_2,z_3\) the heights in row \(q\). Each equation equates \(y_i+s x_i\) to its own block's first label. For a matrix with rank eight at \(t=5\), select a nonzero 8-minor there; this proves full rank except at the selected polynomial's real roots. For the seven matrices with rank seven at \(t=5\), compute the exact generic one-dimensional kernel and select a nonzero 7-minor, so its rank/description need only be rechecked at the selected minor's roots. The replay factors the minors and isolates every real root greater than one, then evaluates the full matrix in the rational or exact algebraic number field of each root. Thus no sampling of real directions is used.

Of 78 generic cases, 71 are full rank, four generic lines force \(a=b=c=0\), and three lines are normalized by \(a=1\) and supported in the two middle rows \(p=1,q=2\):
\[
\begin{array}{c|c|rrrr}
 b,c & H & z_0&z_1&z_2&z_3\\
1,1&1&-1&1-t&1-t&-1\\
1,1&t&-1&t-1&0&-t\\
1,1&t-1&0&t-2&-2&-t
\end{array}
\]
In every row of this table, the nonextreme \(G\) in row 1 is strictly between the \(F\) lower vertex \(Q_1\) and the \(F\) chord \(U_0U_2\) evaluated there. The nonextreme \(F\) in row 2 is strictly between the \(G\) lower vertex \(Q_2\) and the \(G\) chord \(U_1U_3\) evaluated there. Hence both candidate separating hulls each contain an opposite atom. The replay checks these strict inequalities algebraically for all \(t>1\).

The only exceptional roots leaving nonzero kernels are \(t=3/2,2,3\). Twenty-eight one-dimensional geometry candidates survive the strict \(a,b,c>0\), four \(U_i>Q_i\), each inner height strictly between its row extremes, and distinct same-row inner positions checks (2, 24, 2 respectively). Each fails in both orientations by exact closed segment or triangle tests for hull inclusion. No transcendental or numerical inequalities enter the test.

The only four two-dimensional kernels are at \(t=2\). In each case \(a>0\) allows normalization \(a=1\), and the replay checks that the following affine chart is the whole normalized slice (one point with \(a=1\) plus a nonconstant direction with \(a=0\) in a two-dimensional kernel):
\[
\begin{array}{c|rrrrrrrr|c}
(p,q)&a&b&c&H&z_0&z_1&z_2&z_3&\text{necessary guard}\\
(0,3)&1&s-2&1&2s-2&s-2&s&0&-2&s>2\\
(0,3)&1&-4&1&s-4&s-2&-2&0&s&b>0\ \text{impossible}\\
(1,2)&1&s&1&2s&s-2&s&0&-2&s>0\\
(1,2)&1&2&1&s+4&0&s+2&s&-2&s>-4
\end{array}
\]
In the first chart the \(G\) atom at height \(-2\) on row 3 is between the \(F\) points at heights \(-s,0\), and \(F\) at height \(s-2\) on row 0 is between the \(G\) points at heights \(0,s\). The third and fourth charts use the same middle chords and lower vertices as the generic families, with strict inequalities for the indicated guards. This excludes both orientations in the last cases.

**Replay:** `python -B verify-balanced-two-two.py` (SymPy required); exit zero observed. Code SHA-256: `253cb592bd76c03018e6fc7171956f08df6d6cef6fcf32822c3ecc7c0df2a082`. Scope ends at the 6:6 class with some four-line measured view. For a possible 6:6 obstruction outside this theorem, all four views must have five or six occupied lines.
