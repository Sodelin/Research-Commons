# Hand backup for the terminal two size-three split-six charts

This check starts **after** the two-chart exact mass/incidence census for the fixed Gardner \(6,5,5,5\) split-six size-three obstruction. It uses exactly the ordered two-chart JSON emitted by `6555-nonzero-tier-split-six-size-three-complete-census.js` (SHA-256 fef1d92e6a00848d6b33f60c4b791b78d224d473c073d65b84ad63e21f91641f) and embedded in `6555-nonzero-tier-split-six-size-three-complete-label-replay.js` (SHA-256 4afaf91d6210b456135bd5c41b9cc08abbe0e37b4e5ad0d4c2901e2b0e6c0be4). Their `kind` tags are `333` and `334`. The anchor and first two five templates are identical across the two charts; the third five is not needed here. Weight labels \(1,2,3,4\) denote the four ordered tiers.

Label the F atoms by tier: \(1:a,b,c;\ 3:d;\ 4:P,Q,R\). Label the G atoms: \(1:x;\ 2:u,v,w;\ 3:y;\ 4:Y,Z\). The anchor can be fixed, by independent sign/tier relabelings, as
\[
\{a,b,u\},\quad\{P,v,w\},\quad\{c,x\},\quad\{d,y\},\quad\{Q,Y\},\quad\{R,Z\}.
\]
Every pair occurring together already in one projection fiber is forbidden from occurring together in any other projection direction. This applies equally to same-sign pairs.

The first five has exceptional tier groups F\(1,1\)/G\(2\), F\(3\)/G\(1,2\), F\(1,4\)/G\(2,3\), then two equal tier-4 pairs. Its two F tier-1 labels cannot be \(a,b\) together, so up to swapping those choose \(a,c\). Their G tier-2 label cannot be \(u\) (used with \(a\)), so up to swapping \(v,w\) choose \(v\). The compound group's F tier-1 label is \(b\), so its G tier-2 label cannot be \(u\), and must be \(w\); the F\(3\)/G\(1,2\) group then takes \(u\). The compound's F tier-4 label cannot be \(P\), which already shares \(w\), so up to simultaneous interchange of \((Q,Y)\) and \((R,Z)\) it is \(Q\). The remaining equal pairs then force \(R,Y\) and \(P,Z\). Thus canonical first-five groups are
\[
\{a,c,v\},\quad\{d,x,u\},\quad\{b,Q,w,y\},\quad\{R,Y\},\quad\{P,Z\}.
\]
Each independent binary choice is physically labelled and valid at this stage, giving eight compatible first-two partitions per chart.

The second five has exceptional tier groups F\(1,3\)/G\(4\), F\(4\)/G\(2,2\), F\(1,4\)/G\(2,3\), with one equal tier-1 and one equal tier-4 pair. Consider its ordinary F\(4\)/G\(2,2\) group. Its F atom cannot be \(P\), since any two of \(u,v,w\) contain at least one of \(v,w\), both already paired with \(P\) in the anchor.

* If this F atom is \(Q\), the G atoms must be \(u,v\) because \(Q,w\) occurred in the first five. The compound must then use \(w\) and the unique G tier-3 label \(y\), repeating \(w,y\).
* If this F atom is \(R\), the compound cannot use \(Q\) because its \(y\) label has shared a first-five fiber with \(Q\). The compound must therefore use \(P\), whose only available G tier-2 partner is \(u\). But then the ordinary group uses both \(v,w\), repeating their anchor pair.

Thus each chart has eight compatible first-two but zero first-three partitions. The third five, the particular Gardner slopes, and convex separation play no role in this terminal step. This is a hand check of the very same two frozen charts, not a substitute for the preceding census or its transfer guards.
See [the complete branch ledger](weighted-6555-complete.md) for the exact scope and earlier prerequisites.
