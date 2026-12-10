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

## Exact frontier for every simple cycle profile

Every profile has zero total and zero first offset moment, so write it uniquely as (x,−2x+y,x−2y,y), where x and y are the signed counts at offsets 0 and 3. The complete classification is **|x−y|≤1**, with all such integer pairs realizable. Reflection of offsets (0↔3, 1↔2) interchanges x,y, and reversing the oriented cycle negates both. To compute minimum length, use these symmetries to normalize x≥y and x+y≥0. In units n of selected rows (so ordinary cycle length is 2n), the minimum is:
* x=y=0: n=3;
* x=y=m≥1: n=3m−1;
* x=y+1, x=1: n=2;
* x=y+1, x≥2: n=3x−3.

Here is the additional finite certificate. On a row move a→b define Δx=1_{a=0}−1_{b=0}, Δy=1_{a=3}−1_{b=3}; skip contributes zero. On all continuing edges after entry, Δx−Δy=z(dest)−z(source). First moves contribute Δx−Δy−z(dest) equal to 0 or 1; on terminal moves z(source)+Δx−Δy is −1 or 0. Thus total x−y belongs to {−1,0,1}. For x−y=1 the entry must be class 1 (moves 21,23,31) and terminal class 0 (from states 102,210,012,132,312). Let p be the second potential below and use cost 1−3Δx for selected rows, zero for skips. Check p(dest)≤p(source)+cost on interior transitions, p(dest)≤cost on those entries, and p(source)+cost≥−3 on those terminal moves. This gives n−3x≥−3. Both potentials can be checked directly on the generated transitions in the Lean source.

| State | z | p |
|---|---:|---:|
| 000 | 0 | 0 |
| 120 | 0 | -3 |
| 102 | 1 | -3 |
| 210 | -1 | -1 |
| 012 | 0 | -1 |
| 201 | -2 | 1 |
| 021 | -1 | 1 |
| 132 | 1 | 0 |
| 321 | -1 | 0 |
| 312 | 0 | -1 |
| 231 | -2 | 1 |

For x=1,y=0, entry 21 and terminal 01 give a four-edge cycle, optimal since the graph is simple and bipartite. For x≥2,y=x−1, entry 31, continuing 01, terminal 01 give (x,y,n)=(2,1,3). At state 210 insert any number of repetitions of the loop 210→120→201→210 (labels 02,30,01), adding (1,1,3) each time. The sweep degree and closure rules ensure the paths are actual simple column cycles after contracting unique rows, so these are witnesses on the integer graph. For the zero profile, entry 12, continue 20, terminal 01 yield n=3; a four-edge cycle is a rectangle, whose extreme offset (largest column minus smallest row) occurs on exactly one edge, so cannot have zero profile. This proves the table of minima.

**Verification scope:** `generatedEqualsTable` checks the Lean generator against all 39 listed transitions. `fullProfileLocalCertificate` checks the additional local profile/potential inequalities on that generator. The graph correspondence, telescoping interpretation for the broader frontier, and attaining constructions above are hand arguments.
