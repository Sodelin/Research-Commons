# Additional exact two-extra frontiers for the asymmetric triple

Keep the normalized integer offset menu \(S\supset\{0,1,3\}\), radius \(R=\max_{t\in S}|t-1|\), and profile \((2m,-3m,m)\). The row count is \(N=3m+k\); \(k\) is the number of canceled plus/minus pairs. The [preceding packet](https://github.com/Sodelin/Research-Commons/blob/9327bee13b22a8d744ff1d21d1f1bd88ecf1f3c9/research/2026-12-10-proofbridge-endpoints-unequal-ladders-and-seven-seven/asymmetric-two-extra.md) gives the exact \(k=2\) band \(F<m\le2F-1\), where \(F=\lfloor(2R-1)/3\rfloor\), for any allowed extreme, and excludes \(k=2\) above it at radii 4–7.

The new exhaustive certificate excludes \(k=2\) above the band at **radii 8–11** for every sub-menu of radius \(R\). No inference is made about larger untested radii. This is not a no-cycle result above the band: the [constructive all-extra upper bound](https://github.com/Sodelin/Research-Commons/blob/9327bee13b22a8d744ff1d21d1f1bd88ecf1f3c9/research/2026-12-10-proofbridge-endpoints-unequal-ladders-and-seven-seven/adjacent-all-b-ladder.md) assures realization at some larger budget.

## Finite range, including all multiplicities

Work on row layers \(x\) and shifted column layers \(y-1\). Let \(W\) be the number of integer layers in their joint hull, let \(x_c=2u_c>0\) be the number of edges crossing an internal elementary cut, and set \(e=\sum_c(u_c-1)\). The signed profile contributes total edge length \(4m\) after shifting columns, while the \(k\) matched canceled pairs contribute \(2\sum r_i\), with \(r_i=|t_i-1|\). Hence
\[
2m+\sum_i r_i=W-1+e.
\]
Since each row is distinct, \(W\ge N\). In particular at \(k=2\),
\[
\sum_i r_i\ge m+1,\qquad e\le r_1+r_2-m-1.
\]

For the stronger effective multiplicity cap use the [published uniform lattice cut lemma](https://github.com/Sodelin/Research-Commons/blob/aa0f33d0aa326def8952d17999bd2fc783ab2dbc/research/2026-12-10-proofbridge-integer-midpoint-angle-cutoffs-and-weighted-D/uniform-midpoint.md#cut-and-defect-bookkeeping), as already imported for the asymmetric profile in the preceding packet. It applies to its negative matching arcs independently of the positive outer-label ratio. In its notation \(W-N=p+z\), \(q=\sum_i(R-r_i)\), \(k=L+a_0+b_0\), and \(q\ge2a_0+Rb_0\), where \(L,a_0,b_0\) count long negative canceled arcs (radius at least \(R-1\)), nonzero shorter arcs, and zero arcs. The transfer certificate gives \(J\le e+z+b_0\) for marked long junctions; \(J=L-p_L\) and \(p_L\le p+a_0\). Consequently \(q+p+z+e\ge L+a_0+(R-1)b_0\ge k\). Subtract \(N=3m+k\) from the displayed length identity to get
\[
k(R-1)+1-m=q+p+z+e\ge k.
\]
Thus \(m\le 2R-3\) when \(k=2\), and only \(2F\le m\le2R-3\) needs checking.

## Exact search and cut pruning

For each \(m\) in that range, enumerate unordered canceled labels \(t_1\le t_2\) with repetition in \([1-R,1+R]\), rejecting pairs with \(r_1+r_2<m+1\). Their plus multiset is \(2m\) copies of 0, \(m\) of 3, and \(t_1,t_2\); their minus multiset is \(3m\) copies of 1 and \(t_1,t_2\). Translate a row to 0 and rotate the traversal so the first transition uses a negative occurrence of \(t_1\). This works even when \(t_1=1\). For each step choose available plus label \(a\) and next-row minus label \(b\), and compute column \(c=x+a\) and next row \(x'=c-b\). Require distinct source rows and columns and return to row 0 after all \(N\) steps. Histograms use the remaining exact multiplicities. The transition identity means the checked plus columns are also the negative columns on a closed traversal.

Pruning does not assume a row-span restriction. During the walk, keep the number \(X_c\) of already traversed projected edges through each elementary cut. A completed cycle crosses each cut evenly, so its final \(u_c\) is at least \(\lceil X_c/2\rceil\). The monotone current lower bound on total excess is therefore
\[
e_{\mathrm{partial}}=\sum_c\max(0,\lceil X_c/2\rceil-1).
\]
The numbers increase under adding edges, and adding either of the projected edges \(x\to c-1\) or \(c-1\to x'\) rejects a prefix only if \(e_{\mathrm{partial}}>r_1+r_2-m-1\), already impossible. The exact integer increment is 1 when a cut's previous count is even and at least 2; backtracking reverses it. Array indexing does not impose an additional cutoff: each of at most \(2N\) projected edges has length at most \(L=\max(2,r_1,r_2)\), so all layers and cuts of all explored paths lie within the allocated index range. The checker restricts numeric inputs to small integer radii 8–20; no typed-counter overflow is possible there. Any DFS cap abort or actual witness makes the replay fail rather than claiming an exclusion.

## Replay

Run `node verify-asymmetric-radii.js 8 9 10 11`. The asset's native SHA-256 is `9f2d2437f4250fc623be9c016c447de2644722b3d5a4957f6ab75fb399d5c998`. Executed with zero witnesses and zero cap aborts:

| Radius | Largest \(m\) with \(k=2\) | Above-band \(m\) replayed | Candidate pairs | Cut-pruned DFS visits |
|---:|---:|---:|---:|---:|
| 8 | 9 | 10–13 | 114 | 11,141,197 |
| 9 | 9 | 10–15 | 250 | 54,152,577 |
| 10 | 11 | 12–17 | 250 | 137,672,227 |
| 11 | 13 | 14–19 | 250 | 335,327,800 |

The unpruned complete frozen DFS additionally agreed at \(R=8,9\), with 87,617,575 and 424,674,256 calls respectively. The new claims are exact bounded arithmetic, with a prior verified hand/transfer bound making the multiplicity exclusion complete for each named radius. No full Lean claim is made.
