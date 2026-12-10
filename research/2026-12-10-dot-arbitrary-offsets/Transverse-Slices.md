# Complete primitive transverse slices for a congruence-split menu

Research Commons / ProofBridge, December 10, 2026. Hand proof with a separate Lean arithmetic certificate. For D={0,d,2d,t}, t>2d, d does not divide t, put g=gcd(d,t), q=d/g and H=(t−2d)/g. Every balanced profile with signed count at t equal to y=0, q, or −q is attainable by a single simple alternating cycle. No coverage is claimed for the other multiples of q.

Write x=c_0. Weight balance gives `c_2=x−(t−d)y/d` and `c_1=−2x+(t−2d)y/d`, using c_j for the offset jd. The same weight equation forces q|y; the [Lean certificate](ResidueSheets.lean) also proves that the first q multiples of t occupy distinct remainder classes modulo d and that the exact residue period is q. The y=0 slice is the earlier [two-sheet construction](Point-Source-Switches.md) and reversal; the zero profile also has a simple cycle using any three distinct chosen offsets by the [zero-profile construction](README.md).

For y=q use q bridges with plus offset t, each taking the row to the next residue class by +t modulo d. Every bridge has minus offset 2d except the last one. Steps on a fixed residue class use only low offsets. Let (a,b) denote a row step from r to r+a−b via column r+a.

- If x≥0: in the first class ascend x times via (2d,d). Use the first bridge (t,2d), then in that second class descend H+1 times via (d,2d) and x times via (0,d). Use the remaining ordinary bridges, if any, and make the last bridge (t,d).
- If x=−m<0: in the first class ascend m−1 times via (d,0). Use the first bridge, then in that second class descend H+m+1 times via (d,2d). Use the remaining ordinary bridges, if any, and make the last bridge (t,0).

The total displacement q(t−2d)=dH from ordinary bridges is corrected by the local moves and the last bridge change of d or 2d, respectively. Distinct residue classes up to one return ensure distinctness across sheets; each local row run is monotone. In the second sheet the incoming column is the top row plus 2d, strictly above all following low columns, which decrease as the row descends (also at the change from plus d to plus 0). The outgoing bridge column lies in the *next* class, so does not collide with that run. Other sheets have only their incoming bridge column. In the first class the returning column is d if x≥0 and 0 if x<0, strictly below all initial ascent columns when those exist. Thus all columns are distinct as well. Counting plus/minus offsets gives precisely `(x,H−2x,x−q−H,q)`. Reversal handles y=−q for every x. Translation sets row/column labels nonnegative if desired but the construction does not use a fixed bounded grid.

The [runnable replay](Transverse-Slices.js) verified 36,330 cycles including both orientations, with d=2,…,25, 2d<t≤4d+12, t not divisible by d, and |x|≤10. This replay is not the proof for arbitrary x or d. Lean checks only the divisibility and exact sheet period; the cycle geometry is hand mathematics.

Lean 4.19.0 commit 6caaee842e94; exit zero; source SHA-256 7911766f8ed9d9529c09dd87173216c35af5d342fa28b881b84d37882fc4b71f.
