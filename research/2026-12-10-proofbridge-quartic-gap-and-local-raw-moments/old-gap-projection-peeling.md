# Old-only exact projection peeling excludes measurable discrepancy gap at least 7/50
20:30 lane. This supersedes the 1/5 old-only upper bound. In particular it makes the separately proved raw18 conditional 43/250 gap class empty of nontrivial old-exact competitors, so that earlier scalar condition is mathematically true but does no additional work there. Unrestricted raw18 remains unresolved.

For the fixed quartic K, suppose E has the four old X-rays and almost all of \(K\triangle E\) has Euclidean distance at least \(7/50=0.14\) from the true boundary. Then E=K a.e. This is for measurable bodies; the strict projection interval test below uses absolute continuity of planar-to-line pushforwards. An explicit old-only measurable impostor at gap 1/10 gives a positive lower bound independently.

## Exact initial signed cover
Use the two squares and eight exact triangles constructed in `frozen-polygons-sixteenth-repair.md`, and their certified interior and double-exterior frozen regions. For h=1_K−1_E, positive and negative supports respect these old-only regions. Moreover each essential support point is at distance at least its known gap from all open frozen regions: after convolving h with a common nonnegative mean-one bump of any smaller radius, it still has the same exact old null profiles and correct side signs. It must still vanish in every original frozen open region. Since the kernel is strictly positive in its open ball and both signs cannot contribute at the same shifted point, an original support point nearer than the radius to that region would be contradictory. This is the dilation lemma in `no-old-switch-gap-one-fifth.md`. The entire open gap-ball also remains on the originating side of the true boundary.

Start from the two positive rational square-arm boxes and their simultaneous negatives. Recursively bisect alternating coordinates to depth 16, maintaining a plus/minus possibility for each box. Probe the zero shift and 44 rational shifts of length 139/1000 in the signed Pythagorean directions specified in the 1/5 proof. For each probe whose shifted cell can be proved by rational intervals entirely in an open frozen region, discard both signs. If entirely outside true K, discard plus; if entirely in the true interior, discard minus. Use all old shape-square bounds in true K classification, not just the polynomial sign. The implementation can use numerical pretests as hints, but only an exact interval proof authorizes exclusion. All numerical omissions enlarge the computed outer support, never remove a true candidate. Both positive arms plus their central mirrors yield 2588 retained positive cells and 2800 negative cells after 7956 attempted spatial nodes.

## Exact sign-specific projection peeling
For each old form and each remaining cell, compute its **entire closed scalar projection interval** exactly from its corners. Delete a positive cell if for any old form its interval has no overlap of positive length with the union of all current negative intervals in that form. Delete a negative cell symmetrically; all decisions in a round use the previous round. This is valid for any measurable h: each sign has an absolutely continuous pushforward by every nonzero linear form, hence no mass at the finitely many interval endpoints. Matching old marginals forces that sign's mass to vanish on any portion of a projected interval disjoint, up to endpoints, from all opposite coverage. Any contributions from disappearing cells are therefore null. Iterate until a sign is empty. By zero total signed mass, the other sign then also vanishes.

The standalone stored JS rechecks the exact rational polygon guards and computes native counts
```
positive / negative outer cells
2588 / 2800
 856 / 188
   0 / 24
```
The absence of positive sites is the certificate; one need not continue peeling the other rows. This is a finite exact obstruction at the pinned 7/50 gap, not a claim derived from floating LP, finite failed search, or asymptotic zero limit. A signed atomic analogue at exactly the same threshold would require checking endpoint-only overlaps separately and is not asserted. Not Lean-compiled.
