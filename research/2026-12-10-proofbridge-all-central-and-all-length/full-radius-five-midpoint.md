# Unrestricted lattice midpoint: exact radius-five minimum

For a finite integer offset menu containing 0,1,2 and having radius R=max |t−1|=5, consider the signed profile (m,−2m,m) at 0,1,2, with zero elsewhere. Then the exact minimum number of selected rows in one simple alternating cycle is
```
N = 2m + ceil((m−1)/3)     (m≥1).
```
This includes menus with either or both extreme offsets. The edge length is 2N. The lower bound is an exact finite transition-potential certificate on the entire enclosing 11-offset menu. Its telescoping conclusion covers every m and every selection of canceled offsets; no cutoff in lengths is imposed. The upper bound is the previously supplied all-k hand construction, whose upper direction requires only one available extreme rather than one-sidedness of the rest of the menu.

## Exact radius-five replay

Translate the full enclosing menu [−4,6] to offsets 0,…,10. The desired nonzero profile is now (m,−2m,m) at offsets 4,5,6. Assign the signed profile weights
```
q = (3,4,5,6,7,0,7,6,5,4,3).
```
A transition selecting plus offset a and minus offset b has integer weight q[a]−q[b]−6; a skip has weight zero. The companion JavaScript reconstructs the complete reachable frontier graph by streaming successor states and finds an integer potential h. A second pass checks h(u)+w≤h(v) for every directed edge u→v of weight w. The certified state/edge counts and potential are:
```
reachable states (including terminal): 751682
transition edges:                      10025947
start h:                               0
terminal h:                            2
potential range:                       [−61,5]
construction scans / edge visits:      1024173 / 13776812
```
Telescoping over the start-to-terminal walk of any physical cycle gives q·profile−6N≤2. For this target, q·profile=14m, hence N≥2m+ceil((m−1)/3). Every sub-menu has only cycles already in the full menu, so the same lower bound applies to it. No Lean verification of the physical sweep or the full graph is claimed.

## Completeness and packing

Process the integer rows in increasing order. At row r, its live columns are r,…,r+10. Each column tracks empty, both signed slots used, or one signed slot used. The open alternating paths in the processed portion pair up the singly used columns as their endpoints; their endpoint signs are opposite. A selected row uses two distinct allowed offsets, and may use only previously unused plus/minus slots. It either creates a new path, extends an open path, joins two distinct paths, or closes one path. Closure is allowed only when it closes the last remaining path and terminates the walk. A skip does not change incidences. On every nonterminal transition shift the frontier by one, and never drop an endpoint, since no later row can reach its departing column. Empty initial state and a single final closure therefore capture every finite simple alternating cycle (after translating its first selected row); they do not admit a disconnected union of cycles.

With W=11 live columns and B=W+2, encode column i as 0 if empty, 1 if full, 2+j if it is a used plus endpoint paired to j, and B+j if it is a used minus endpoint paired to j. Each code fits in a base-32 digit. The rightmost column is always empty before the row is processed, so a nonterminal key needs just ten digits (<2^50) and is an exact JavaScript integer. Shifting decreases each surviving partner index by one; the implementation starts from that generic shifted key, then corrects the two selected slots and any surviving path endpoints they relink. If the departing column is empty or full, neither chosen endpoint can be at that column; if it is open, one must be there and use its unfilled sign. A final closure is its own terminal key. These updates stream all transitions without storing ten million edges. The checker uses no approximate numerical step: its relaxations only propose h values, and the subsequent complete inequality pass is what certifies the bound.

## Upper-witness dependency, in brief

For m=1 use the two-row primitive. For m≥2 let k=ceil((m−1)/3), A=m−1−3(k−1), and reflect if needed so t=6 is available. A block (a,b,l) starts with the row-permutation step a−b from plus offset a to the next row's minus offset b, followed by |l| regular ±1 steps of sign l with (2,1) or (0,1). For k=1 take (t,1,A),(2,t,−(A+1)). For k≥2 take (t,1,A), k−1 copies (t,1,3), (2,t,−2), k−2 copies (0,t,−2), and (0,t,−(A+1)). The companion all-length midpoint proof gives the disjoint row intervals and noncolliding replacement columns; its construction uses only 0,1,2,t. The all-length source remains the key mathematical dependency for the upper bound.

This settles the two-sided radius-five case, beyond the previously certified radii three and four. The explicit candidate q_R(t)=2R−2−|t−R| for t≠R and zero at t=R, cost scale 2(R−2), is still unproved uniformly for R≥6.
