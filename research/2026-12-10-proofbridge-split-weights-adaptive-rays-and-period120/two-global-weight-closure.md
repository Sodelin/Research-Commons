# Two distinct atom weights are impossible for the remaining four-view 6:6 switches

Nolan Downard and Dot, December 10, 2026. This follows the [weighted four-fiber exclusion](https://github.com/Sodelin/Research-Commons/blob/e18e02a3d0ceb6b721e9e23046f949f1d004977d/research/2026-12-10-proofbridge-generic-moments-and-uniform-rays/Weighted-Six-Four-Fiber-Exclusion.md).

**Claim.** A nonzero signed planar atomic measure on six distinct positive and six distinct negative centers, all centers distinct, annihilating four distinct linear projections, cannot use exactly two different absolute atom weights if each projection occupies five or six lines. In fact, with any number of distinct weights, if there is no \(2{:}1\) projection block, all the atom weights are equal. Using the preceding four-row obstruction, a convex-separated four-view \(6{:}6\) switch with nonuniform weights must therefore have **at least three different absolute weights and a \(2{:}1\) block**. This is a twelve-atom result, not a claim for arbitrary measurable competitors.

Here a projection block is the set of atoms on one measured projection line; \(i{:}j\) is its count of positive and negative atoms, not their masses. Each block contains both signs. A six-line view consists of six \(1{:}1\) blocks. A five-line view is either type A (one \(2{:}2\), four \(1{:}1\)) or type B (one \(2{:}1\), one \(1{:}2\), three \(1{:}1\)). This follows by distributing one surplus atom of each sign among five nonempty blocks. Any distinct pair of atom labels can share at most one measured line, since the two line directions would otherwise coincide.

## When no view has a \(2{:}1\) block

Write \(\delta_w\) for the number of positive weight-\(w\) centers minus the number of negative ones. If all \(\delta_w=0\), then any sole \(2{:}2\) block in any view has matching multisets of weights, because every \(1{:}1\) block already contributes zero to the count difference of each weight. Each weight tier therefore vanishes under all four projections independently. Any nonempty tier needs at least four centers of each sign: each center must meet an opposite center in each of four different views and cannot repeat one. Six of either sign do not allow two such tiers.

Otherwise every view is type A, and its \(2{:}2\) block must realize the same pair of unequal weight multisets, as determined by the positive and negative parts of \(\delta\). Indeed balanced two-element multisets cannot be different and share an element, since their other elements would then have equal weights too. In particular \(|\delta_w|\le2\) and the positive and negative parts of \(\delta\) each sum to two.

For any weight \(w\) that occurs on both signs, choose an atom from the sign with no positive multiset surplus at that weight (either sign when \(\delta_w=0\)). That atom is matched by equal weight in a \(1{:}1\) block in every view. It needs four distinct partners, so the other sign has at least four such atoms. Therefore there are at least \(4-|\delta_w|\ge 2\) singleton-block occurrences for that weight in each view. Only four singleton blocks are available. Two shared weights would each use exactly two slots and force \(\delta_w=2\) for one and \(\delta_w=-2\) for the other. The trade would then equate two copies of different weights, impossible. So the four singleton blocks all use the sole shared weight. At least one sign does not use that shared weight in its trade (the trade multisets are disjoint). Its other two atom labels would therefore be the same pair in every \(2{:}2\) block, a repeated pair. This contradicts distinct directions.

## Assume exactly two weight values

By the preceding argument there is a type B view. Its three-atom block implies the weight values are \(c,2c\), with one heavy atom and two opposite light atoms. Scale \(c=1\), and let \(h\) be the number of heavy atoms on either sign: it is the same on both signs by equal total masses and six atoms per side. Put \(\ell=6-h\). In any type A \(2{:}2\) block the opposite multisets of these two weights must agree (the number of heavy weights determines the sum), so one may pair equal weights there. In a type B view exactly one heavy atom of each sign splits against a pair of opposite light atoms; the remaining atoms pair by equal weight.

Let \(b\) be the number of type B views. Each heavy atom needs at least \(4-h\) splitting appearances, as it has at most \(h\) distinct equal-weight partners across all measurements; each such appearance consumes two distinct opponents of light weight. Thus \(b\ge h(4-h)\) and each heavy splits at most \(\lfloor\ell/2\rfloor\) times. A light atom must similarly split in at least \(4-\ell\) views.

* \(h=1\): its sole heavy atom on either sign needs at least three splitting appearances but has only five opposite lights, not six.
* \(h=4\): only two lights of each sign exist, so their pair can appear in at most one type B view; each light needs at least two such appearances.
* \(h=5\): no type B block is possible with one light per sign.
* \(h=2\): all four views are type B and each heavy atom splits in exactly two views.
* \(h=3\): exactly three views are type B and each heavy atom splits in exactly one view, since each has only three opposite light partners.

## Two heavy centers per sign: exact first moment

Let \(A_0,A_1\) be positive heavy centers, \(B_0,B_1\) negative heavy. In each view exactly one heavy pair meets; across four views these are all four pairs \(A_iB_j\). Their directions \(d_{ij}=B_j-A_i\) are distinct. The three centers \(A_0,A_1,B_0\) cannot be collinear (otherwise \(d_{00},d_{10}\) coincide), so normalize them to \((0,0),(1,0),(0,1)\), and write \(B_1=(u,v)\). Under this normalization
\[
d_{00}=(0,1),\ d_{01}=(u,v),\ d_{10}=(-1,1),\ d_{11}=(u-1,v).
\]
The pairwise cross determinants are \(-u,1,1-u,u+v,v,1-u-v\), all nonzero. These conditions include every denominator used below.

In view \(d_{ij}\), the other positive heavy \(A_{1-i}\) splits against two negative lights, and the other negative heavy \(B_{1-j}\) splits against two positive lights. Each heavy splits twice, using all four opposite lights across its two distinct lines. Therefore each sign's lights are the four intersections of its two line pencils. Indeed each light belongs to one line of each pencil, no cross-pencil lines here are parallel, and each pair of pencil lines contains at most one common point. Four distinct lights force all four intersections.

For negative lights the pencil lines are at \(A_0\) in directions \(d_{10},d_{11}\), and at \(A_1\) in directions \(d_{00},d_{01}\). For positive lights they are at \(B_0\) in directions \(d_{01},d_{11}\), and at \(B_1\) in directions \(d_{00},d_{10}\). The point at intersection of \(X+\mathbb R d\) and \(Y+\mathbb R e\) is \(X+d\,\det(Y-X,e)/\det(d,e)\). Applying this formula gives light coordinates
\[
\begin{split}
G:&\quad (1,-1),\quad(v/(u+v),-v/(u+v)),\quad(1,v/(u-1)),\quad(1-u,-v),\\
F:&\quad (u,v+1),\quad(u(u+v-1)/(u+v),(uv+u+v^2)/(u+v)),\\
  &\quad(u,(uv+u-1)/(u-1)),\quad(u-1,v+1).
\end{split}
\]
Their signed first-moment difference is \(5(u-1,v+1)\). The signed heavy contribution is \(-2(u-1,v+1)\). Hence the whole signed planar moment is \(3(u-1,v+1)\). It must be zero, since at least two independent linear projections vanish. This gives \(u=1\), contrary to the nonparallel directions \(d_{00},d_{11}\).

## Three heavy centers per sign: parallel light triangles

The three type B views use three distinct pairs of light atoms per sign, because a pair cannot repeat in two directions. Thus they use each of the three pairs, forming two noncollinear triangles with corresponding side directions. Index their light vertices \(P_i\) (positive) and \(Q_i\) (negative) by the view \(i\) for which they are the unique unpaired-by-heavy light, i.e. both are opposite the corresponding side of their triangle. These two remaining light vertices are paired with each other in that view, so \(P_i-Q_i\) is parallel to the corresponding side. Affinely normalize \(P_0,P_1,P_2\) to \((0,0),(1,0),(0,1)\). Parallel corresponding sides give \(Q_0=(x,y), Q_1=(x+\lambda,y), Q_2=(x,y+\lambda)\). The three remaining mixed light pairs give \(x+y=0\), \(x+\lambda=1\), \(y+\lambda=1\). Thus \(x=y=0,\lambda=1\), making all three opposite-sign light centers coincide, which is forbidden.

**Verification:** hand proof with an independent exact symbolic replay for the four pencil intersections per sign, determinant guards and signed first moment. Run `python -B two-global-weight-heavy-moment.py` with SymPy. Code SHA-256 `3c3ce9144168431522cc91343e119cae7c94e8258ef823f2debb3fee2c53e84a`. No Lean claim.
