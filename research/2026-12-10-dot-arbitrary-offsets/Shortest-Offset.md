# Shortest offset cycles near the edge-count floor

Research Commons / ProofBridge, December 10, 2026. Hand proofs from independent constructive and obstruction lanes. Not a complete shortest-length formula. See [offset definitions and earlier constructions](Distant-Offset.md).

Fix D={0,1,2,t}, integer t≥3, and target signed profile mU with U=(1,−2,1,0). If m=1, 4 edges suffice and are minimal. For m≥2, the minimum is exactly 4m+2 when t≥m+2. If 3≤t≤m+1, every realization costs at least 4m+4 edges. No realizations beyond the unit step exist for t=3, by the previous classification.

Write n for the number of positive edges (half the cycle's total length). n≥2m because the positive part has mass 2m. At equality every row step is ±1: plus 0 or 2 paired with minus 1. A closed simple row walk cannot consist of nearest-neighbor moves on the integer line unless it has two steps; m≥2 excludes that. At n=2m+1, the count profile forces exactly one extra occurrence on each side, of the same offset.
- If that offset is 1, the plus 1 must pair with a minus 1, which would give a backtrack. If it is 0, the only minus 0 must pair with plus 2 (positive 1 is unavailable), giving one +2 row step and otherwise ±1. Removing the +2 step leaves a simple nearest-neighbor path joining points distance two, hence two moves and n=3, impossible. The extra offset 2 is the reflected version.
- For an extra t, start at row 0 with (a,t), a∈{0,2}. The only other long move is (t,1), of increment t−1. Every ordinary step between or after the long moves is ±1. The two stretches must be monotone (a direction change repeats the previous row), and both signs occur when m≥2. Thus there are exactly four patterns to inspect.
- For a=0 and positive first, the row moves (0,t), then m×(2,1), then (t,1), then (m−1)×(0,1) close the loop. The early row block is [−t,−t+m], the later rows lie in [1,m−1], apart from closure row 0. Columns visited are 0, then [2−t,m+1−t], then m and [1,m−1]. All distinct within either vertex type precisely if t≥m+2; for t≤m+1 the early column block hits 0 or a later row block already intersects.
- For a=2 and negative first, the early rows are [2−t−m,2−t], and later rows [1−m,0]. Simplicity requires t≥m+2. Then columns are 2, the negative block [3−t−m,2−t], the long move at 2−m, and the final block [3−m,1], all distinct.
- In a=2 and positive first, the initial column 2 is revisited by the final down steps whose columns are [1,m]. In a=0 and negative first, the initial column 0 is revisited in the final up steps with columns [2−m,1]. Hence neither works.

## Improved uniform upper bound, even when t is fixed

For every integer t≥4 there is a simple cycle with
n ≤ 2m+1+ceil((m−1)/(t−3)).
This improves the previous n≤3m when t>4 in the appropriate range. Its limiting slope tends to the unavoidable floor 2 as the fourth offset grows, but no fixed-t slope optimality is claimed.

Use row-sweep notation ab for the directed arc from column r+a to r+b, then advance r one (a row subdivides the arc). Start with 2t. The live path has origin r+1 and sink r+t−1 at the next current row r. For any 1≤k≤t−3, use
    [21]^k, t1, skip^(t−k−2), [01]^(k−1), 0t .
The first k arcs prepend to the origin one column at a time up to r+k+1, without touching the sink because k≤t−3. At row r+k, t1 moves the origin to r+k+t, strictly beyond the old sink. Skips reach row r+t−1, the old sink. The k−1 arcs 01 grow the sink through r+t+k−2, just short of the origin; 0t then moves it to r+2t+k−2. The new row r+t+k−1 has the same relative live endpoints; all other departed columns are empty or complete. The block contributes kU at a cost of 2k+1 arcs. Partition m−1 into chunks of size ≤t−3 with ceil((m−1)/(t−3)) chunks. Close with t1, skip^(t−2), 01 as in the previous packet. Entry plus closure contributes U at cost three. This proves the bound, separate from the near-floor exact minimum.

Independent finite replay: 2,520 chunked cycles for 4≤t≤48 and 1≤m≤56; 1,035 short witnesses in the same range with 2≤m≤t−2. The checks verified simplicity, one connected component, signed counts, and stated lengths. The all-level proofs above are not derived from the replay.

## Exact asymptotic slope at seven fixed offsets

For t=4,…,10, the [finite-state dual certificate](OffsetSlope.js) proves n≥ceil((2+1/(t−3))(m−1)), which matches the leading coefficient in the upper bound. Unlike the witness replay above, it proves a bound for **all** m in each of these seven fixed menus.

Let k=t−3, let x denote the signed count at offset 0, and y that at t. Each non-skip row arc carries weight w=k−(2k+1)Δx+(k²+1)Δy; skips have weight zero. The graph sweeps rows from left to right, keeps the in/out degree bits of the t live columns plus the endpoints of each existing directed path, and drops an old column only if empty or complete. It permits closure only when the closing arc joins the two ends of the sole live path; all other new arcs extend or join paths. The bit tests enforce one incoming and one outgoing at an occupied column. An entire simple directed cycle appears as an accepting sweep by sorting the occupied rows and inserting its gaps; its prefixes are never closed before the last arc. Thus the generated automaton includes all realizations without any bound on row count. For each fixed t below, exact integer relaxation produces a potential D with D(start)=0, D(j)≤D(i)+w(i,j) for every nonterminal edge and D(i)+w(i,terminal)≥−(2k+1) at every terminal. Telescoping gives k n−(2k+1)m≥−(2k+1) on this ray since x=m,y=0. The code independently checks each inequality and finite reachability/potential integrity after relaxation. No Lean claim for the automaton or graph reduction.

| t | States | Nonterminal edges | Terminal edges | Sweeps (incl. final check) | Minimum terminal |
|---|---:|---:|---:|---:|---:|
| 4 | 39 | 107 | 10 | 4 | -3 |
| 5 | 135 | 377 | 10 | 5 | -5 |
| 6 | 507 | 1387 | 10 | 6 | -7 |
| 7 | 2043 | 5549 | 10 | 7 | -9 |
| 8 | 8759 | 23355 | 10 | 10 | -11 |
| 9 | 39959 | 105737 | 10 | 9 | -13 |
| 10 | 190979 | 498795 | 10 | 13 | -15 |

This does not give the exact minimum for every multiplier nor a lower slope for t≥11.

## Uniform lower from unit cuts and cancellation budgets

For every t≥3, m≥2 and attainable profile m(1,−2,1,0), write c_x for the number of canceled occurrences on each sign at offset x, and d=Σc_x=n−2m. Then
m ≤ c_0+c_2+t c_t−c_1−max(0,c_1−c_t)
and, in particular, n≥2m+ceil(m/t). This retains more information than the unweighted edge bound: canceled offset 1 worsens this budget, and it forces (t−1)c_t≥m−d+2c_1+max(0,c_1−c_t). It is still weaker than the exact leading slope proved for t≤10.

Contract each pair of edges around a column into a row step of signed length a−b, with its plus/minus offsets a,b. At each integer cut a nearest-neighbor step occurs at most once because the row cycle is simple and has more than two rows. That cut must then be crossed in the reverse direction by some long step, by conservation of signed crossings. Counting incidences gives n ≤ Σ g(|a−b|), with g(1)=0 and g(j)=j+1 for j≥2 (no zero-length steps). Decompose offset occurrences into the canonical signed profile and extras c_x on both signs. A positive extra at t can be charged t, a negative extra at t charged t+1, and negative extras at 0 or 2 charged 3; other extras carry zero. These charges dominate g for every step: non-t long jumps can only pair 0 and 2, requiring a negative extra at one of them. A t-step with negative t costs ≤t+1. A t-step with positive t costs ≤t unless b=0, when the negative extra at 0 supplies the rest. Ordinary steps cost zero. Each plus-1 occurrence is an extra and cannot use a minus 1 in the same step. Paired to a minus 0 or 2 it wastes all 3 units of charge on that row, and paired to a minus t it wastes 1 (the charge is t+1 and the cost t). At most c_t such pairings can use minus t. Therefore n≤3(c_0+c_2)+(2t+1)c_t−c_1−2max(0,c_1−c_t), which rearranges to the stated result. Closing the gap to the symbolic slope 2+1/(t−3) would require another obstruction beyond row-cut conservation.
