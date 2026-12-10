# An additional annular-path exclusion: extra a, (+a,+a,−a,+T) unmatched

Let a≥2, D=a+1, T=a+2. At winding six and excess seven on {0,1,a,D,T}, suppose c_a=4,c_T=3, the number of paired crossings is C=5, and (α,τ,u)=(2,1,0) with the sign conventions of the companion proofbridge-2026-12-10-1930-five-offset-annular-path-two-C5-prunes.md (SHA-256 84a03eb1c0f0abdc3f10d9162a44cd09f11109084f666e60b283874a7f639cde). Then no cycle exists, for any a. In particular this is a third symbolic five-crossing template exclusion. No claim is made that all excess-seven templates are impossible at larger gaps.

The annular nesting and directional ++/−− ports are as in the companion proof. There are no mixed links (d=0), no unmatched negative T, therefore no exterior leaf. The counts are p=2,n=3. Contracting the three −− links in the six-vertex path leaves exactly three active pure −− blocks. Each contains a mark, and the four marks are two positive a, one negative a, and one positive T. Exactly one block contains a pair of marks; it must include +T, since a +T-only block is impossible by the companion source argument.

## Source geometry for a lone +a mark

A pure −− block carrying just a +a mark cannot be a singleton: horizontal balance would leave no plus D, so it could not have a ++ attachment. If nontrivial, its lowest/source vertex has the +a mark and exactly one minus D from its upper −− incidence. More generally, the following argument applies to any such source with only +a on that vertex even if other marks are on later vertices of the same block. Its one plus D follows from degree-one balance.

Write r for the −D row, so its incoming column is r+D. Its outgoing edge is +a: plus D would give a null loop and plus 0 followed by −1 would enter its lower mate, whereas plus 0 followed by −D would need a different minus-D column. Then the −1 after +a leads to row r+a−1. The unique plus D is at some row q, reached by ordinary descending steps. At column r+D the incoming positive must be +0 from row r+D: the only possible +D source is the already used row r and the unique +a is used at r. Thus the row path reaches r+D after the plus-D step q→q+a, and then returns to r by −D. In particular

    r+1≤q≤r+a−1,  and the rows [r+D,q+a] occur on the upper descending run.

If this source has a left ++ attachment, it is its upper port and uses its only +D at q. The crossed lower partner column q+a cannot accommodate the partner's continuation. If q=r+1, it is already the column r+D of the source's minus D and so cannot have the partner positive incidence. If q≥r+2, its outgoing −1 would enter q+a−1 in that upper run. Negative a enters q, already used; −D would be a disk, and negative T is absent. There are no mixed ports or extra ordinary labels. Hence the source cannot have a left ++ attachment. Any block whose source has only the positive-a mark must be the lowest block.

## Finish the two possible paired groups

If +T shares its block with −a, the two other blocks are marked only by their respective +a edges. Both would have to be lowest, impossible.

Otherwise +T shares with one +a and the other +a is lone in its own block. The lone +a block must be lowest. The paired +a/+T block is therefore not lowest and has a left ++ attachment at its lowest vertex. It cannot be a singleton: two positive long marks and no minus D violate degree-one balance. In a nontrivial block its lowest/source vertex must carry at least one of its marks. If that source carries just +T, use the companion source obstruction; if it carries just +a, use the preceding source geometry (it cannot have that left attachment). If it carries both, then exactly one minus D and the two positive long labels leave no plus D, again impossible at that left attachment. All choices fail.

This is a hand proof; it consumes the nesting, path and port orientation facts, not any bounded finite computation.
