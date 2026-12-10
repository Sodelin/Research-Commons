# Winding-seven lower bound: N(a,7)≥7(a+1)+8 for all a≥2

For the adjacent five-offset ray on {0,1,a,a+1,a+2}, winding seven, there is no simple connected cycle of excess k≤7. Consequently the eventual κ_7 is at least 8. The known two-winding return upper gives k≤9 for a≥5, so the remaining eventual question is 8 versus 9. This is a hand bound, not an exact κ_7 result, and independent of the completed κ_6 computation.

## Reduction and local rules

The odd saturation theorem proofbridge-2026-12-10-1745-five-offset-odd-saturation-tree-obstruction.md excludes k≤m−1=6 (the paired lower already forces at least six). If k=7 then c_a,c_T≥3 and at least one of them is exactly three, hence C=6=m−1. Every smoothed constituent is degree-one essential, and the crossing graph is the path of seven constituents in annular nesting order. See proofbridge-2026-12-10-1930-five-offset-annular-path-two-C5-prunes.md for directional ports: ++ upper is higher, −− upper is lower; at an up RR is higher and at a down RR is lower. In particular −− directions from upper to lower increase in this order.

Use the −−/mixed skeleton with all anomalously marked vertices retained. Every skeleton block has a mark or a down (the usual pure −− source obstruction); an up connects two distinct supported marked vertices and merges their mark groups. Exterior ++ leaves are upper and therefore only possible at the very highest endpoint, with their lower partners using unmatched negative T. At a ++ whose upper side is an unmarked RR-down vertex (its other port being down), that vertex has one plus D and the full interval [q,q+a], so it similarly requires negative T in its lower partner. The rigid RR-down proof is in proofbridge-2026-12-10-1930-five-offset-annular-down-rigid-screen-README.md. In a skeleton block with one down, no up and no marks, the down must be its first link: any −− chain before it would have an unsupported source at the low end. Thus such a block, without an available negative T anywhere, can only be the globally lowest block (otherwise its first RR-down vertex is that rigid upper ++ port).

Also use the local lone-positive-T source rule: a pure −− block carrying only one +T is impossible, by forced short null return at its source (or, if isolated, absence of any plus D incidence). The source formulation and proof are in the two-C5-prunes note above.

## Extra ordinary pair

If the seventh pair is at 0,1,or D, all selected a/T edges are crossed and there is only one anomalous mark (−0, +1, or original −D). Both arms of an up need distinct marked components (there are no disks), so no up, and sign balance gives no down. Thus p=n=3 for the counts of same-plus and same-minus. All pure −− portions need the single mark, so there is at most one active skeleton block. There is no exterior leaf, since there is no unmatched negative T. No same-plus could connect two active blocks, contradiction.

## Extra exceptional pair

Now there are two unmatched edges of the larger label and none of the other. Let α,τ count positive unmatched a,T, and u,d,p,n be the up, down, same-plus and same-minus numbers. As the two up arms are in different essential components and cannot be supported by opposite labels, at most one up can occur. For extra a any up requires both unmatched −a marks; for extra T it requires both +T marks.

**Extra a.** Here τ=0, (p=3-u), (d=u+1-α), and there is no exterior because no negative T is available. If α≥1 there is no up; α=2 makes d negative, and α=1 leaves p=3 but at most two marked blocks and no down. If α=0,u=0, then p=3,d=1 and at most two marked blocks plus the down block, insufficient for the four blocks needed by the three ++ links. If α=0,u=1, then p=2,d=2. The two −a marks are joined by the up; thus three active blocks are both necessary and the maximum possible (one two-mark up block and the two down supports). The two standalone down blocks are unmarked and would both have to be lowest, impossible.

**Extra T.** Here α=0, (p=4-τ-u), (d=u-1+τ). If τ=0, then u=0 and d<0. If τ=1, u=d=0, p=3; at most two marked blocks and one exterior leaf can support at most two ++ links. If τ=2,u=0 then p=2,d=1, no exterior; exactly three active blocks are required. The two positive T marks must each form a pure −− block separate from the down, prohibited by the lone-positive-T rule.

The only remaining sign case is τ=2,u=1, where p=1,d=2 and no exterior. There are two active skeleton blocks separated by the sole ++. Both +T marks are exactly on the two ends of the same up, so one block is unmarked and the other contains the up. If the unmarked block were higher, its first link would have to be down: a first −− link would have an unsupported source, and no up belongs there. Its first vertex would therefore be a rigid unmarked RR down with a left ++, requiring negative T, impossible. Thus the marked up block is higher. Its first vertex must provide the upper port of the sole ++ and has one internal link because the block contains the up:
* If that link is up, the first vertex is CC-up and has one +T, no minus D, no other mark, hence no plus D by horizontal degree one. It cannot supply the left ++.
* If that link is −−, the unmarked first vertex is an unsupported source.
* If that link is down, the first vertex is an unmarked rigid RR down requiring negative T across the left ++.
All options are impossible. This closes k=7.

The upper comparison uses the primitive winding-one seed and three winding-two returns V_1Z, costing D+3(2D+3)=7D+9 for a≥5. The excess-eight branch remains genuinely open.
