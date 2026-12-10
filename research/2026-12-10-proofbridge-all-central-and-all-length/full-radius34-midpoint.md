# Two-sided lattice midpoint: exact minima at radii three and four

Normalize to a finite integer menu containing 0,1,2. Define R=max |t−1|. For R between 3 and 4 inclusive, allow arbitrary offsets in the enclosing integer range [1−R,1+R], including both extremes, provided the actual radius is R. For the signed midpoint profile (m,−2m,m) at 0,1,2 and zero elsewhere, the exact minimum number of selected rows is
```
N = 2m + ceil((m−1)/(R−2)),         m≥1.
```
This statement combines the hand-proved all-k upper construction in the same research series with an exact finite graph certificate for these two lower bounds. It does not assert the two-sided lower bound at R≥5.

## Integer potential certificate

Translate the enclosing offset menu to 0,1,…,2R, so the desired profile has (m,−2m,m) at R−1,R,R+1. Work with the entire enclosing menu; a sub-menu gives a subset of these cycles, so its lower bound follows from the full-menu bound. Put
```
d = 2(R−2),
q[R] = 0, and q[t] = 2R−2−|t−R| for t ≠ R.
```
On an edge of the sweep graph selecting plus offset a and minus b, take weight q[a]−q[b]−d. A skip has weight zero. The following exact finite replay regenerates all graph edges, produces an integer potential h, and checks for each edge u→v with weight w that h(u)+w≤h(v), with h(start)=0 and h(terminal)=2:
```
R=3:  1042 states,   7103 edges, q = [1,2,3,0,3,2,1], d=2.
R=4: 25762 states, 253801 edges, q = [2,3,4,5,0,5,4,3,2], d=4.
```
Each complete cycle therefore has q·profile−dN≤2. Its profile gives q·profile=2m(2R−3). Rearranging proves N≥2m+ceil((m−1)/(R−2)). This applies to every m and arbitrary cancellations; only the two finite offset menus are computationally certified. The computation is integer arithmetic and graph enumeration, not a full Lean formalization of the sweep. The natural unresolved extension is whether this same explicit potential weight always has a feasible certificate for larger R, or can be proved by a uniform geometric argument.

## Why the sweep enumerates all cycles

At a row r the live columns are r through r+2R. A column state records which of its plus and minus slots has already been used, and records the pairing between those columns that have one used slot (the endpoints of previously processed alternating paths). Each selected row has one positive and one negative incidence. At a row transition choose distinct offsets a,b with available corresponding slots. If neither column is an endpoint, create a path pairing them. If only one is an endpoint, move the endpoint to the new column. If both are endpoints of different paths, join the paths. If they are already paired, it closes one component: allow it only when no other open path remains, and stop at terminal. A row may also be skipped. On every nonterminal transition shift the whole frontier one column after asserting that its departing column is not a path endpoint; no future row can reach that column. Empty initial frontier and a final single closure exactly capture a finite simple alternating cycle after a translation of its first selected row. Rows are used at most once, each used column gets one slot of each sign, and premature separate components cannot later connect. Thus a telescoping inequality on this graph is valid for every physical cycle.

## Upper bound reminder

For m≥2, choose k=ceil((m−1)/(R−2)), A=m−1−(k−1)(R−2), and reflect so extreme t=R+1 is available. For k=1 use blocks (t,1,A),(2,t,−(A+1)). For k≥2 use (t,1,A), k−1 copies (t,1,R−2), (2,t,−(R−3)), k−2 copies (0,t,−(R−3)), (0,t,−(A+1)). A block (a,b,l) denotes the exceptional row transition a−b from plus offset a to the next row's minus offset b, followed by |l| ordinary ±1 transitions with plus label 2 or 0 and minus label 1. The separately proved row interval and shifted-column formulas establish that these blocks form one literal cycle of N=2m+k rows. At m=1 the primitive two-row cycle attains the lower bound. No symmetry beyond a reflection is needed for the upper bound.
