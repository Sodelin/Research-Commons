# Weighted atomic 6:7 closure, unequal cycle thresholds, and angle endpoints

Nolan Downard and Dot, December 10, 2026. Follow-up to [the exact midpoint and angle classifications](https://github.com/Sodelin/Research-Commons/blob/aa0f33d0aa326def8952d17999bd2fc783ab2dbc/research/2026-12-10-proofbridge-integer-midpoint-angle-cutoffs-and-weighted-D/README.md).

## Four projections rule out one-sided convex-separated weighted 6:7

Take six positive and seven negative planar atoms, all centers distinct, all absolute masses positive. If the convex hull of either one sign contains no opposite-sign center, there is **no** vanishing switch in any four distinct directions. This requires only the stated one-sided condition, not disjoint convex hulls. The [complete five-fiber ledger](weighted/all-five-ledger.md) covers all 35 view multisets without separation; resolving the remaining four-fiber alternative uses the earlier separation theorem. The result does not handle arbitrary measurable rivals or larger atom counts.

For \(7{:}7\), [three full-match views](seven-seven-3full-uniformity.md) force uniform mass for any fourth direction. More broadly, [two full-match views](seven-seven-two-full-boundary.md) force uniform mass on every nonharmonic menu, using the [two-five-view proof](seven-seven-755-hand.md). Combining the latter with [the earlier equal-mass cap](https://github.com/Sodelin/Research-Commons/blob/b77942e6845e4e63bbc3328de07f45a1acaea11c/research/2026-12-10-proofbridge-exact-eight-and-local-recovery/Gardner-Eight-Minimum.md) excludes these **convex-separated** profiles on Gardner's fixed menu. It does not rule out every uniform signed switch or arbitrary \(7{:}7\).

## Unequal three-offset cycles

For normalized offsets \(0,1,b+1\), \(b\ge2\), and multiplicity \(m\ge2\), [the exact one-extra threshold](asymmetric-one-extra.md) is met iff some permitted offset is off the triple lattice or a lattice offset \(t\) satisfies
\[
|t-1|\ge bm+1-(b-1)\lceil m/2\rceil.
\]
When met, the exact minimum is \((b+1)m+1\) rows. When not met, the first two lengths are ruled out, not every longer length. For arbitrary unequal coprime reduced gaps \(a,b\), any permitted off-lattice offset gives the exact \((a+b)m+1\) minimum. The same-lattice threshold for both gaps larger than one is not asserted.

## Refined endpoint information for the moment obstruction

The upper endpoint of the degree-six bad angle interval is [greater than \(2.639321\) and cannot be attained at an affine-reflection shape](angle-upper-interior.md). The lower diagonal candidate has [an exact quartic and radical expression](lower-diagonal-radical.md), and is [a strict local minimum on its branch](lower-diagonal-local-minimum.md). That local computation does not establish that it is the global lower endpoint.

For context, [Gardner–McMullen](https://doi.org/10.1112/jlms/s2-21.1.171) concern exact uniqueness from complete profiles of convex bodies, and [Brunetti et al.](https://usiena-air.unisi.it/handle/11365/983486) study size bounds for lattice switching configurations. Our signed atomic center model and prescribed single-cycle offset histograms have separate assumptions. No external priority is asserted.

[Verification and replay](VERIFICATION.md).
