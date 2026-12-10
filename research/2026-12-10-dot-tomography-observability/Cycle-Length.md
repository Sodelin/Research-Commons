# Exact shortest four-offset cycle for a multiple of the primitive step

**Theorem.** In the bipartite graph with rows L_i, columns R_j, and allowed offsets j−i in {0,1,2,3}, the minimum length of a simple cycle with signed offset profile m(1,−1,−1,1) is **6m−2** for every positive integer m. The sign uses the difference of the two alternating matchings, oriented to make m positive.

## Upper bound

Start at row 0 and take m−1 ascending row steps of +3, each via positive offset 3 / negative offset 0. From row 3m−3 take a step of +2 via (3,1), reaching row 3m−1. Descend through the positive nonmultiples of 3 in decreasing order, omitting row 1, and finish at row 0; on the descending path use positive offset 0 and negative offset 1 or 2. The upward columns are the positive multiples of 3 through 3m, and the downward columns are exactly their distinct nonmultiple source rows. The rows and columns are therefore simple. There are m ascending and 2m−1 descending steps. Positive counts are (2m−1,0,0,m); negative counts are (m−1,m,m,0). Their difference is m(1,−1,−1,1).

## Lower bound: a finite potential for all lengths

Contract each row of a simple oriented cycle to the directed arc from its positive column (offset a) to its negative column (offset b). A chosen row contributes exactly one such arc; an unchosen row contributes none. The result is a single directed cycle with column indegree and outdegree one. Sweep rows left to right. Before processing row i, arcs already processed can touch future columns i,i+1,i+2 only, since offsets are at most three. Every retired column must have degrees (0,0) or (1,1). Encode a retained column by 0 unused, 1 only outgoing, 2 only incoming, or 3 both used. Prior to closure the processed arcs are a union of directed paths; there are at most two open endpoints because they come in pairs and there are only three retained columns. Hence there is at most one path, determined for closure purposes by its two endpoints. A step appends an empty column i+3, skips or adds an arc if its outgoing and incoming slots are unused, requires column i to be unused or complete, and retires column i. An arc from the end of the current path to its start is terminal; a single cycle cannot continue building after that. Conversely every actual cycle's sweep follows these transitions starting from 000.

Set w(a,b)=2−3(1_{a∈{0,3}}−1_{b∈{0,3}}), and w(skip)=0. The reachable states, potentials, and transitions below are complete under the stated rules. Terminal transitions close the component. If i→j continues, d(j)≤d(i)+w; if i→done, d(i)+w≥−3. Both assertions can be replayed with the included finite generator and certified on the explicit table in Lean. Starting at d(000)=0 and telescoping gives total w≥−3. For n selected rows with profile m(1,−1,−1,1), total w=2n−6m is an even integer, hence ≥−2. It follows that n≥3m−1 and the cycle has at least 2n≥6m−2 edges.

| State | Potential | Continuing moves | Terminal moves |
|---|---:|---|---|
| 000 | 0 | skip→000, 12→120, 13→102, 21→210, 23→012, 31→201, 32→021 |  |
| 120 | -3 | 20→210, 30→201 | 10 |
| 102 | 0 | 10→120, 30→021 | 20 |
| 210 | -2 | 02→120, 03→102 | 01 |
| 012 | 1 | skip→120, 23→132, 31→321 | 21 |
| 201 | -1 | 01→210, 03→012 | 02 |
| 021 | -1 | skip→210, 13→312, 32→231 | 12 |
| 132 | 5 | 30→321 | 20 |
| 321 | -1 | skip→210, 13→312, 32→231 | 12 |
| 312 | 0 | skip→120, 23→132, 31→321 | 21 |
| 231 | -2 | 03→312 | 02 |

**Verification boundary:** `check_cycle.py` generates and checks the table from the sweep degree rules. `CycleCertificate.lean` checks the stated table and the abstract weighted-path inequality, including parity, with Lean 4.19.0. The graph-to-sweep correspondence and the construction above are hand proofs, not Lean formalizations of the geometric theorem. Related preceding framework: [offset tomography and cycles](https://github.com/Sodelin/Research-Commons/blob/87ebaa2a2a5176d6f7f4b996b95d2933d72c81e8/research/2026-12-09-what-tomography-transfers-to-offsets/README.md). A scoped project conjecture is closed; no broader minimal-switching literature claim.
