# Remaining C6 branches have seventeen tree topologies and a uniformly tiny disk

For winding six, excess seven and a≥10, the gap24 transfer theorem rules out C5 and all ordinary-label extra pairs. A remaining possibility would have C6, extra pair at a or T, and one degree-zero smoothed disk. The two-up cases are already excluded by the hand proof in proofbridge-2026-12-10-1915-five-offset-winding-six-extra-AT-C6-at11-README.md. The following is a symbolic restriction and finite local atlas for that disk, **not** a decision of the remaining global branches.

## Seventeen unlabelled-by-crossing-type topologies, with radial labels

The degree/parity crossing argument makes a tree on six degree-one essential circles and one contractible disk curve. Order the essential circles by the two ends of the annulus. Any essential-essential link is between neighbors: the connector inside the original isolated crossing disk cannot cross an intervening essential circle. The contractible curve lies in one band of the complement of the six essential circles, and its only possible neighboring essential vertices are the boundary circle(s) of that band, by the same connector argument. Thus its degree is at most two. In either of the two outside bands it is a leaf on the unique outermost extreme. For each of the five inside bands it is a leaf at either boundary, with the full five-link essential chain unchanged, or it joins both boundaries and replaces their direct link, which must be absent by tree acyclicity. There are 2+5·3=17 resulting possibilities with the inherent radial labels.

For a disk attachment to the essential curve below or above its band, the disk occupies the higher or lower port, respectively. In the small crossing disk the two local arc directions and the left-side positive-end convention for the essential curve specify this without needing an orientation convention for the disk itself. Thus its left attachment can be high ++/low-row −−/RR-up/CC-down; its right attachment is the other arm.

## Uniform lift bounds for the disk

Let m_a^+,m_a^-,m_T^+,m_T^- count the unmatched marked edges actually on the disk. Their sum is at most two. Let d^-,d^+ count all minus-D and plus-D edges on the smoothed disk, including its original plus D. The minus-D count comes only from its incident −− arms, so d^-≤2. Write U,D_0 for its numbers of up/down arms (U≤1). Because its winding is zero, its lifted horizontal and vertical net displacements are both zero. The horizontal equation gives

    d^+−d^- = m_a^-+m_T^-−m_a^+−m_T^+.

Using this in the vertical equation gives the exact number o of ordinary negative-one arrows:

    o=m_a^-+m_T^+−m_a^+−m_T^-+U−D_0.

The number of ordinary positive-zero arrows is also o: bipartite color-changing steps occur equally often in each direction even with mixed same-color steps, and the nonordinary counts balance by the horizontal equation. Hence 0≤o≤3. The sum of positive horizontal increments is d^-+m_a^-+m_T^-≤4. The sum of positive vertical increments is d^++2m_T^++U≤d^-+m_a^-+m_T^-+m_T^++U≤5. A closed lattice walk spans no more than its total positive increments in either coordinate. Thus the disk fits in a 4-by-5 **index-span** rectangle and has at most sixteen arrows (≤4 plus D, ≤2 minus D, ≤2 marks, ≤2 mixed, ≤6 ordinary). For a≥10 a deck identification cannot identify distinct lift vertices here, since one nonzero deck shift changes j by at least a. The disk can be enumerated once in the integer lift with no dependence on a or on the physical row span of the rest of the cycle.

As a simple special case, an unmarked disk with no up has no down (o=−D_0) and no ordinary arrows. Its only possible arcs are ±D, which must alternate between the same row and column. Thus it is a two-edge disk. The lower/upper smoothed incidence is allowed to reuse that edge inside the disk; only the restored original one-cycle witness must be simple.

## Finite local atlas

Run `node c6-one-disk-screens.js`, frozen SHA-256 500ac0ca0d36a006a3dab9b15a56b45ba8acd177f20a9e8eab2e04903e8634f9. It enumerates each possible pair of side/type incidences (or a single side), each disk subset of the two unmatched marks, and the forced original +D and ordinary counts. Starting at its tagged left port, or right if alone, enumerate all cyclic words with matching colors, no repeated lift vertex except final return, and exact closed lift. It omits some extra local support and anchor constraints, so it is a **necessary disk atlas**, not a certificate that every listed shape embeds in a full original solution. No true disk is lost.

Across the eight remaining sign/up templates, before the local walk check the counts of nonnegative pilot inventories are [32,52,17,45,13,35,11,19], after the disk walk check [20,42,6,30,6,24,8,16]; their anchored lift-word counts are [36,112,8,40,8,30,10,18]. The frozen replay exited zero in 0.110 seconds. All generated disks actually have coordinate spans at most three and at most thirteen arrows. To finish eventual κ_6 one must combine these bounded disk choices with the six essential neighbors at a reference gap (e.g. 24); this atlas does not decide that compatibility.
