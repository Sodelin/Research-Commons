# Three sole 2:2 six-line views plus five lines, nonzero tier count

**Claim.** For four distinct planar projection directions, there is no (7:7) distinct-centre signed atomic switch with positive absolute masses, nonzero global signed unweighted tier count, and line profile (6,6,6,5) in which all three six-line views use a sole (2:2) block. Hull separation and Gardner's particular menu are not required.

This finishes the residual four-triple case of `proofbridge-2026-12-10-seven-seven-6665-three-balanced-block-filter.md`. That note proves that all three exceptional trades concur at (U), that every binary split tier is supported on the trade's surplus weights, and that the five-line view consists of four nontrivial triples and one equal pair. That note rules out the same-split three-exception branch by its two inventory arguments. No five-line case with fewer than four triples remains.

## Four-triple row types

Swap signs if needed and sort the four surplus occurrences as (A<C≤ D<B); equal pair sums and disjoint supports put the two extreme weights on the same side. Thus (A+B=C+D), with (δ=e_A+e_B-e_C-e_D). Translate the common point (U) of the three trades to the origin. Every tier signed first moment is zero.

Write (T(a,b)=e_a+e_b-e_{a+b}). Each of the four triples has signed discrepancy either (+T) or (-T), and there are exactly two of each orientation. The total signed label moment (sum over tiers) is zero, so, after sorting distinct intercepts, the orientations are (+,-,-,+) or the opposite: the alternating or same-side sign placements would give strictly unequal two-intercept sums. Both intercept pairs have the same midpoint. Rescale the projection form by a positive factor, writing its levels as (c+(-1,-z,z,1)) with (0<z<1). For unsigned split types (p,q,r,s) in that order, write (d=p+s-q-r=±δ). Zero first moment gives

`c d+z(q-r)=p-s`.

This is an exact two-variable linear test over at most four tier coordinates.

The companion standalone `proofbridge-2026-12-10-seven-seven-6665-three-balanced-block-replay.js` enumerates every ordered quadruple of split types from the three or four sorted tiers. A binary split candidate uses two light indices not exceeding one another and strictly below its root index; it is safe to include numerical candidates before testing their masses. There are (356) signed-count compatible tuples for (C<D) and (32) for (C=D). A nonzero (2×2) minor in the coefficient matrix gives both unknowns exactly, after which cross-multiplication tests the remaining coordinates and (0<z<1). Exactly four distinct-tier rank-two tuples pass, all of which simultaneously require either (2A=D=2C), or (A+C=B=2A), impossible since (A<C). In the rank-one case the replay only tests augmented rank consistency, giving a safe relaxation: all (24) distinct-tier and (8) equal-middle survivors have exactly three occurrences of one unsigned split and one of another, whose difference is (±δ). All integer operations are far below JavaScript's exact range. The replay was executed in hosted V8.

As the difference of those two split types has positive size two, they are either equal-root types with separate light pairs, or two different-root types sharing one light occurrence. The equal root would be (A+B), strictly larger than every allowed tier, so is excluded. For completeness in the different-root case, when the positive-count split is (p=T(x,a)) and negative-count split is (q=T(x,b)), the signed tiers of (p-q) are the F light (a) and F root (x+b), versus G light (b) and G root (x+a). The largest distinct tier must be the F root (B); therefore (a=A) and the opposite light (b) and opposite root (h=x+A) are the two middle occurrences. These identities are valid with a repeated middle weight or a repeated split light.

## Incidence contradiction

Since the two unsigned vectors are distinct and both have coordinate sum one, they are linearly independent. The lone split type's row intercept is zero by vanishing first moments, so its line also passes through (U). The sole equal pair carries no discrepancy. For any two different lines through (U), a shared atom must be at (U), and that atom has only one sign.

* If the singleton is (q), signed count (δ=p-q) makes it ordinary: F (B) against G (x,b). The other split appears twice reverse and once ordinary, so there is an F (h). If (U) is not an F centre, the three trades contribute six distinct F (A,B) centres and the singleton supplies a seventh distinct F (B), leaving no F (h). If (U) is an F centre, the three trades and singleton supply eight distinct G centres.
* If the singleton is (p), it is reverse: F (x,A) against G (h). Among the other three splits, (q) is reverse once, so there is a G (B). If (U) is not a G centre, the three trades and singleton supply seven distinct G centres all in the two middle tiers, leaving no G (B). If (U) is a G centre, the three trades and singleton supply eight distinct F centres.

All cases contradict seven centres per sign. Together with the antecedent this closes the three-sole-(2:2) branch for nonzero signed tier count.

See [the proof and dependency index](6665-index.md) for the exact scopes of the complementary cases.
