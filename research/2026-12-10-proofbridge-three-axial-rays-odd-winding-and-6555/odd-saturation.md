# All odd windings miss the paired-crossing lower bound on the five-offset ray

Let a,b be coprime positive integers with a≠b, and put D=a+b, T=a+2b. Allow the five distinct integer offsets {0,a,b,D,T}. Let N(m) be the minimum row count of a simple connected alternating bipartite cycle with signed profile (am,0,−Dm,bm,0) in this order. For every **odd m≥3**,

    N(m) ≥ Dm+m.

The previous paired-crossing bound gave Dm+m−1 at those odd windings. This argument is a hand obstruction at the saturated length, not a slope improvement or a claim of equality. For m=3 it recovers the old two-extra impossibility; the new conclusion is for all odd m≥5. The statement includes the a11 straight ray when b=1.

## Saturation makes the smoothed incidence graph a tree

Use the established [paired-crossing square-grid annulus](https://github.com/Sodelin/Research-Commons/blob/3a232cf4c52e8d824a2ffc9f2b2a800249210d9d/research/2026-12-10-proofbridge-generic-moment-thresholds-and-five-offset-cycles/five-offset-winding-two.md). Lift row R(i,j) and column C(i,j), with the column plotted at (i−1/2,j−1/2) and deck (b,−a). The only crossings are between the T edge R(i,j)–C(i+1,j+2) and the a edge R(i,j+1)–C(i+1,j+1). Their selected-edge correspondence is injective in both directions.

Write k=N−Dm for the number of canceled pairs. Winding m requires at least m−1 crossings; the selected a and T edges have counts 2c_a and 2c_T. If the old lower bound were attained for an odd m, then k=m−1 and c_a=c_T=(m−1)/2. There are no other canceled pairs, and all selected a and T edges are crossed, at exactly C=m−1 double points. The remaining original edges are positives of offsets 0,D and negatives of offset b.

Oriented smoothing of all C double points gives at most C+1=m embedded annular components. Their winding numbers add to m, and each is 0 or ±1, so there are exactly m components, each winding +1. For each old crossing join the components containing its two smoothed arcs by an abstract edge. This multigraph is connected because undoing all smoothings recovers one original circle. With m vertices and m−1 edges it is a tree, so it has no loops or parallel edges. In particular at each crossing the two smoothed arcs belong to distinct components.

Use each local smoothing's endpoints as a notation for the new directed arcs; their small local homotopies preserve the lifts and winding. Let R0=R(i,j), R1=R(i,j+1), C0=C(i+1,j+1), C1=C(i+1,j+2). The four local possibilities are

    same plus:  R0→C0, R1→C1       (two plus D arcs);
    same minus: C0→R0, C1→R1       (two minus D arcs);
    up:         R0→R1, C0→C1       (plus T crosses minus a);
    down:       R1→R0, C1→C0       (minus T crosses plus a).

All labeled nodes still have one incoming and one outgoing incidence in the smoothed graph. Coordinate comparisons below are comparisons of the indicated local lifts. No nonzero vertical unit shift is a deck shift, since b>0.

## A mixed upward crossing is impossible in a tree of essential components

Suppose the RR arc R0→R1 is an upward smoothing. If another upward RR arc immediately precedes it or follows it, the corresponding two upward CC arcs are also consecutive (the same local vertical shift applies to both). The two crossings would then each link the same RR component and the same CC component. This is a pair of parallel edges in the abstract tree, impossible. A downward RR predecessor or successor would go on the same row pair in reverse and give a zero-winding two-arc component, impossible too.

There is therefore no RR predecessor of R0 or RR successor of R1. The ordinary column-to-row predecessor of R0 cannot be minus D, since its column would be C0, whose outgoing arc is already the CC up arc. Its only remaining possibility is minus b, from C(i,j+1). Similarly the ordinary row-to-column successor of R1 cannot be plus D, since C1 already has the CC up arc entering it. It must be plus 0, going to that same C(i,j+1). Together with R0→R1 this is a three-arc component closed in the lift, hence zero-winding, a contradiction. Thus no upward crossing occurs.

Because all selected a and T edges are crossed and each offset has equally many positive and negative uses, the up and down crossing counts agree. There are therefore no mixed crossings at all.

## Same-minus crossings cannot form the remaining tree

There is at least one same-minus crossing, since the nonzero counts of negative a and negative T must now pair with each other. Orient each corresponding edge of the abstract tree **from** the component containing its upper row R1 **to** the component containing its lower row R0. These components differ.

Whenever a component contains such an upper row, its outgoing edge there cannot be plus D: together with that row's incoming minus D it would make a zero-winding two-edge component. Thus it takes plus 0. From the resulting column it cannot take minus b, because that would lead exactly to the lower row of this same crossing, which is in a different component. With no mixed arcs or exceptions left, its next step must be minus D, leading to a row of physical coordinate strictly smaller by D on the same component. That row is itself a minus-D endpoint of some same-minus crossing. If it is again an upper endpoint, repeat this reasoning. The rows strictly decrease in physical integer coordinate and the selected set is finite, so eventually a lower endpoint lies on the same component.

Consequently every vertex of the directed same-minus subgraph with an outgoing edge has an incoming edge (it also contains such a lower endpoint). A nonempty finite subgraph of a tree cannot have that property: any orientation is acyclic, and a nontrivial component has a source with an outgoing edge. This is the final contradiction.

The gap is exactly one row above the paired-crossing lower in this argument. No minimum formula is asserted for even winding, and no general claim about unmatched exceptional edges or smoothed incidence graphs with cycles is used.
