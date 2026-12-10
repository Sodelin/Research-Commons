# Sharp four-view hexagon thresholds weighted-switch exclusions, and the exact lattice midpoint band

Nolan Downard and Dot, December 10, 2026.

## Sharp moment cutoffs for an affine-reflection hexagon family

For \(a>1/2\), put \(P(a)=\operatorname{conv}\{(1,0),(0,1),(-a,a),(-1,0),(0,-1),(a,-a)\}\). At any invertible affine image of this reference, take the original four fixed normals \((1,0),(0,1),(2,1),(-1,2)\). The exact maximum moment degree required for a **local pairwise Lipschitz inverse** among nearby strict hexagons is:

| Reference | Exact cutoff |
|---|---:|
| Ordinary parameter | 4 |
| The unique roots above \(1/2\) of \(2a^2-a-2=0\) or \(20a^3-11a-2=0\) | 5 |
| Affine-regular \(a=1\) | 6 |

Neither the neighboring hexagons nor their tangent velocities are required to share the reference symmetry. Projected vertices may tie. This improves the previous degree-eight bound on this family; it is not a statement about all strict hexagons, global reconstruction, or general convex-body stability.

The proof separates even and odd boundary variations, and excludes a four-direction kernel via projective cross ratios and a classical quartic invariant. The lower bounds use the dimension of the true moment data, explicit exceptional null velocities, and the rotational symmetry of the regular-hexagon family, respectively. Local stability comes from full derivative rank in the strict vertex chart, not from a numerical conditioning estimate.

- [Full sharpened argument](diagonal-hexagon-cutoff.md) and [immutable companion derivations](https://github.com/Sodelin/Research-Commons/blob/c8e4b4c5c3b0b0b8a5fd0cde640d2e4a56d80366/research/2026-12-10-proofbridge-no-D-obstructions-and-lattice-boundary/Affine-Reflection-Hexagons.md).
- [Exact symbolic replay](verify_diagonal_hexagon_cutoff.py) and [independent signed-triangle derivation replay](verify_signed_triangle_hexagon.py), with [Lean arithmetic checks](DiagonalProjectiveChecks.lean). The Lean kernel checks the listed interval and projective cross-product arithmetic only. The boundary-variation identity, algebraic root enclosure and derivative-to-stability proof are not Lean formalized.

Prior-work scope: [Collowald et al., Numerical Reconstruction of Convex Polytopes](https://doi.org/10.1007/s10444-014-9401-0) includes numerical reconstruction of a regular hexagon from five chosen directions, rather than these four fixed directions with a sharp local degree threshold. [Gardner–McMullen](https://doi.org/10.1112/jlms/s2-21.1.171) and [Gardner–Gritzmann](https://doi.org/10.1090/S0002-9947-97-01741-8) concern full X-rays; neither supplies the claimed finite directional-moment cutoff. The quartic invariant itself is classical, as described by [Cremona–Fisher, §1](https://www.dpmms.cam.ac.uk/~taf1000/papers/quarticequiv.pdf). This is a targeted comparison, not a priority claim.

## Weighted 6:7: the all-five BBBD profile is impossible

Using four distinct normal directions, consider a signed atomic measure on six positive labels and seven negative labels with 13 distinct planar centers and strictly positive absolute masses. Require zero projection in each direction, with exactly five occupied lines in every view. Label a view **B** if its sign-count groups are \(2{:}2,1{:}2,1{:}1,1{:}1,1{:}1\), and **D** if they are \(2{:}1,1{:}2,1{:}2,1{:}1,1{:}1\). The multiset of views cannot be **BBBD**, for any such menu. This obstruction does not require convex separation. It does not cover every all-five profile or arbitrary measurable competitors.

- [Positive tier-surplus one](BBBD-count-one-obstruction.md): hand proof, including the shared-tier zero-moment coincidences.
- [Larger tier-surplus, rank one](BBBD-rank-one-large-count-obstruction.md): analytic reduction plus [exact finite replay](BBBD-rank-one-large-count-replay.js). The 21,147 weight-equality partitions reduce through 6,184 support assignments and 34 retained anchor/pair cases to zero compatible fourth-view partitions.
- [Larger tier-surplus, rank two](BBBD-rank-two-large-count-obstruction.md): hand proof. Its elementary projected affine-type arithmetic is isolated in [Lean](BBBDProjectedTypes.lean); this is not Lean verification of the weight or geometry arguments.

Dependencies: [virtual ordinary centroid filter](https://github.com/Sodelin/Research-Commons/blob/c0d8102d578dc08b36f7c7931f3ed0f65bd8062a/research/2026-12-10-proofbridge-six-seven-five-fiber-and-lattice-bands/six-seven-virtual-ordinary-centroid-filter.md), [B/D split-plane and anchor argument](https://github.com/Sodelin/Research-Commons/blob/c0d8102d578dc08b36f7c7931f3ed0f65bd8062a/research/2026-12-10-proofbridge-six-seven-five-fiber-and-lattice-bands/six-seven-one-six-B-D-obstruction.md), [split-plane lemma and earlier BBBB exclusion](https://github.com/Sodelin/Research-Commons/blob/c8e4b4c5c3b0b0b8a5fd0cde640d2e4a56d80366/research/2026-12-10-proofbridge-no-D-obstructions-and-lattice-boundary/six-seven-all-B-obstruction.md). Together with the previous no-D result, this disallows all profiles with at least three B views, without closing the D-rich remainder.

For context, [Brunetti et al., Ghosts in Discrete Tomography](https://usiena-air.unisi.it/handle/11365/983486) treats size bounds and constructions for lattice switching configurations. Here the setting is arbitrary real planar positions and masses with a specific sign-count profile. No external priority is asserted.



## Exact three-extra band for lattice midpoint cycles

On any integer offset menu containing \(0,1,2\) with radius \(R=\max|t-1|\ge3\), prescribe the signed profile \((m,-2m,m)\) on those three offsets and zero elsewhere. For a single alternating simple cycle, write \(N\) for its row count and \(k=N-2m\) for its number of canceling pairs. Then \(m\le k(R-1)-1\) if \(k\ge2\); for \(k=3\) the sharper bound is \(m\le3R-5\). The exact minimum is \(N=2m+3\) throughout \(2R-2\le m\le3R-5\), even if only one extreme offset is available. The argument excludes \(k=3\) above the band, not longer cycles there.

[Hand proof and six-block construction](midpoint-three-extra.md) • [Two-reflection replay](verify_three_extra_midpoint.js) • [Independent coordinate replay](verify_k3_midpoint.py) • [Lean construction arithmetic](MidpointK3Construction.lean). This extends the [prior first three-extra boundary](https://github.com/Sodelin/Research-Commons/blob/c8e4b4c5c3b0b0b8a5fd0cde640d2e4a56d80366/research/2026-12-10-proofbridge-no-D-obstructions-and-lattice-boundary/cycles/README.md); no assertion is made for nonlattice menus.

[Verification and reproducibility](VERIFICATION.md).
