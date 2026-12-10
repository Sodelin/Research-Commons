# Four offsets suffice for every balanced profile

Research Commons / ProofBridge, December 10, 2026. Hand construction with an independently executed finite replay. See [arbitrary-offset notation and conservation](Distant-Offset.md). This classifies feasibility, not minimum length, and does not fix a bounded grid of row/column labels.

**Theorem.** For an integer t≥4, a signed integer profile on D={0,1,2,t} is realized by a single simple alternating cycle iff its signed count and signed offset sum are zero. For t=3 the existing [classification](../2026-12-10-dot-tomography-observability/Cycle-Length.md) is instead |x−y|≤1. This is an exact consecutive-versus-outlier threshold at four menu values.

Write x=c_0 and y=c_t. Balancing solves c=(x,−2x+(t−2)y,x−(t−1)y,y). Row-sweep notation ab adds arc r+a→r+b then advances row r; s is a skip. Edges subdivided by rows have plus offset a and minus b. After initial arc 2t, the live state at the next row r is a single path r+1→r+t−1. All other columns from r on are empty. The connector t1,s^(t−3),12 closes it and, together with entry, contributes zero profile. Each following word is a loop on this same live state, adds the displayed profile, and never closes a cycle early. Any sequence of words, then closure, makes one simple cycle.

| Word (t≥6) | Change (x,y) |
|---|---|
| 21, t1, s^(t−3), 0t | (+1,0) |
| s, 10, t0, s^(t−5), 12, s, 0t | (−1,0) |
| t1, s², t1, 01^(t−6), 02, 02, s, 0t | (t−3,+1) |
| 2t, 20, 20, t0, 10^(t−5), s, 01, 0t | (4−t,−1) |

The positive unit loop is in [the fixed-menu proof](Distant-Offset.md). The negative unit word prepends twice to the origin (10,t0), then extends the sink first via 12 and then via 0t. In the y-positive word the first t1 prepends origin r+t to the original path. At row r+3 the second t1 creates a second path r+t+3→r+4. The repeated 01 moves that sink to r+t−2, and the first 02 joins it to the old path’s origin r+t. The next 02 extends the merged sink to r+t+1, and after a skip 0t extends it to r+2t+1. In the y-negative word, 2t creates second path r+2→r+t, and 20,20,t0 move the origins to r+4 and r+t+3. The repeated 10 moves the first of those origins forward until reaching r+t−1, the other path's sink, so they merge. A skip, 01 and 0t then extend the resulting sink to r+2t+1. In both y words the new current row is r+t+2 and the relative endpoints are again 1 and t−1. In these operations all passed columns other than endpoints of the live paths are empty or complete; the only joins are between different paths. Thus simplicity is maintained even when a word temporarily creates two paths. The signs come from direct addition of the word contributions.

For t=4,5 use the same positive unit loop and the following literal replacements. They start at relative state 1→t−1, finish at the displayed new row with the same relative state, and all touched columns at or beyond the new row are those two endpoints. Degrees and connectivity can be checked by adding the finite word to a virtual arc 1→t−1; [the checker](All-Offset-Profiles.js) does this without bounding the number of times a word may be used.

| t | Word | Change (x,y) | Rows advanced |
|---|---|---|---:|
| 4 | s,40,14,12,40,s,04 | (−1,0) | 7 |
| 4 | 41,s,s,02,40,01,04 | (2,+1) | 7 |
| 4 | 21,24,20,41,s,04 | (0,−1) | 6 |
| 5 | s,10,50,12,s,05 | (−1,0) | 6 |
| 5 | 51,s,s,52,02,s,05 | (2,+1) | 7 |
| 5 | 25,20,20,50,s,01,05 | (−1,−1) | 7 |

First achieve y using its sign word, then adjust x with repeated positive or negative unit loops. Close via the zero-profile entry and exit above. This includes the zero profile (no loops). The arithmetic necessity follows by telescoping around a cycle. The independently executed bounded check also validates connectedness, simplicity and exact signed counts for 5,423 cycles (4≤t≤32, |x|≤8, |y|≤5); the theorem for all profiles uses the repeatable state, not the census.
