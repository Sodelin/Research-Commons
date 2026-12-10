# Actual raw eighteenth repair at one slope with a prescribed discrepancy gap
Hand proof with exact BigInt replay. This is a restricted competitor theorem, not unrestricted measurable uniqueness.

For the fixed quartic K, the four old profiles together with the single raw eighteenth moment of \(L=x+(4/5)y\) determine K up to null sets among measurable competitors E satisfying
\[
 \operatorname{dist}(z,\partial K)\ge43/250
 \quad\text{for almost all }z\in K\triangle E.
\]
That exact threshold is 0.172 in Euclidean (x,y) coordinates. No result here for smaller or zero gaps, other inclinations, or whether there exists a nontrivial old-exact competitor meeting the stated gap without the scalar. An old-only result separately excludes gap at least 1/5.

**Why the sign test can be restricted.** The ten exact old-direction inscribed polygons (two squares and two base triangles with quarter-turns) and old strips give the open frozen set F in `frozen-polygons-sixteenth-repair.md`. By the gap-dilation lemma in `no-old-switch-gap-one-fifth.md`, the support of any old-exact sign-compatible h with the stated gap is at distance at least that threshold from F. The entire open ball of that radius about each essential support point also stays on a single true side of \(\partial K\); now either side is allowed, not just positive support.

**Finite exact certificate.** The native replay `gap-constrained-eighteenth-repair-replay.js` generates all ten exact guard sets using rational intervals and the two IVT triangles, and uses the 45 zero/signed Pythagorean probes from the old gap replay, now of length 171/1000 when nonzero. The length is strictly less than 43/250. The first square and central reflection leave only the positive horizontal and vertical arm boxes specified in the m16 proof. In each positive arm recursively bisect a Cartesian cell. A cell is declared impossible for a discrepancy site only if one of these strict conditions passes with **exact rational** interval comparisons:
1. A probe shift places all of the cell inside one frozen region (one polygon's interior or two fully violated edges, or outside an old strip).
2. Two probe shifts put the whole cell strictly on opposite sides of the true oval, one inside K and one outside. Probe distances are below the gap, so no support point can have this property. The inside test includes both shape-square sides to avoid the false branch.

Otherwise the cell must be certified by the exact bivariate Bernstein expansion of \(R_{18,L}>0\), where \(\mathcal D(QR_{18,L})=L^{14}\). The replay computes the rational multiplier recurrence, substitutes the exact slope 4/5 in all coefficients and uses exact de Casteljau subdivision. It may use an ordinary floating prefilter to decide **which proofs to try** at a given cell; it always rechecks a candidate discard with exact rational enclosures and no floating value ever authorizes a discard. Missing a candidate discard can only make the replay fail conservatively. Receipts: horizontal arm 1445 nodes, depth 25, 16 positive leaves and 707 masked leaves; vertical 15 nodes, depth 7, 6 positive leaves and 2 masked leaves; no failed cell. Central symmetry covers the two negative arms.

Then \(QR_{18,L}\) is a sum of old polynomial ridges and a nonzero constant multiple of \(L^{18}\), by the same polynomial kernel calculation as in the earlier repair. Under matching profiles and scalar, \(\int QR_{18,L}(1_K-1_E)=0\), but the verified positivity on every possible gap-constrained discrepancy site gives strict sign unless the difference is null. The argument covers the specified gap case despite the earlier global polynomial-only obstruction. It does not prove unrestricted uniqueness for raw degree 18. Not Lean-formalized.

**Scope clarification (2026-12-10):** The [new old-view-only bound](../2026-12-10-proofbridge-quartic-gap-and-local-raw-moments/README.md) excludes nontrivial measurable competitors already at gap 11/100. Thus the earlier raw-18 implication at gap 43/250 is valid but the added moment is unnecessary there. This does not settle unrestricted raw-18 or alter the raw-16 intervals.
