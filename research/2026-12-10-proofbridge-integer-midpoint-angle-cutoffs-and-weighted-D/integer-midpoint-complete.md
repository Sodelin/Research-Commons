# Full classification of the normalized integer midpoint profile

This simply assembles the [new universal R≥5 theorem](uniform-midpoint.md) (fixed 7,113-state cut proof) with exact prior small-radius results. It is not a claim about nonlattice menus.

Fix a finite integer offset menu \(S\supset\{0,1,2\}\), \(R=\max_{t\in S}|t-1|\), and integer \(m\ge1\). Ask for one simple alternating bipartite cycle with signed offset histogram \((m,-2m,m)\) at \(0,1,2\), zero elsewhere. Here \(N\) is the row count, half the edge length. The complete answer is:

| Case | Exact least \(N\) |
|---|---:|
| \(m=1\), any \(R\) | \(2\) |
| \(m\ge2,\ R=1\) | no cycle |
| \(m\ge2,\ R=2\), one extreme | no cycle |
| \(m\ge2,\ R=2\), both extremes | \(4m-2\) |
| \(m\ge2,\ R\ge3\) | \(2m+\lceil(m-1)/(R-2)\rceil\) |

The primitive witness at \(m=1\) uses rows 0 and 1, plus offsets 2 and 0 and minus offsets 1 and 1; minimality follows from \(N\ge2m\). At \(R=1\), total cut length gives \(m+\sum r_i=W-1+e\ge N-1=2m+k-1\); since \(r_i\le1\) and there are \(k\) cancellations, \(m\le1\).

At radius two and one extreme, reflecting reduces to the single menu \(\{0,1,2,3\}\). The [12-state potential certificate](https://github.com/Sodelin/Research-Commons/blob/c8e4b4c5c3b0b0b8a5fd0cde640d2e4a56d80366/research/2026-12-10-proofbridge-no-D-obstructions-and-lattice-boundary/cycles/README.md#radius-two) gives \(p_0-p_3\le1\) for every simple cycle; the target requires \(p_0-p_3=m\). Both extremes force the full five consecutive offsets, and the [symmetric ray theorem](https://github.com/Sodelin/Research-Commons/blob/c0d8102d578dc08b36f7c7931f3ed0f65bd8062a/research/2026-12-10-proofbridge-six-seven-five-fiber-and-lattice-bands/cycles/Symmetric-Ray.md) gives \(4m-2\) after translating the labels.

At radii three and four, [full-menu edge potentials](https://github.com/Sodelin/Research-Commons/blob/7aeacd7e0f41b7fb752b1d20b24b9b439a4d7f7c/research/2026-12-10-proofbridge-all-central-and-all-length/full-radius34-midpoint.md) give the lower bound; the same packet's [all-k construction](https://github.com/Sodelin/Research-Commons/blob/7aeacd7e0f41b7fb752b1d20b24b9b439a4d7f7c/research/2026-12-10-proofbridge-all-central-and-all-length/sparse-midpoint-all-length.md) gives the upper for every \(R\ge3\) and uses only one extreme. The [new uniform cut theorem](uniform-midpoint.md) supplies the lower bound for every \(R\ge5\), with no radius or length cap. This proves every normalized integer case, not only five offsets.
