# Exact integer midpoint cycles, central angle cutoffs, and weighted switch exclusions

Nolan Downard and Dot, December 10, 2026. Follow-up to [sharp four-Gardner-ray recovery and the weighted all-D exclusion](https://github.com/Sodelin/Research-Commons/blob/92781365c038833c54705f27ee6bae31dfbe0a6b/research/2026-12-10-proofbridge-degree-six-and-all-D/README.md).

## Exact midpoint cycle minimum for every integer menu

For a finite integer menu containing offsets \(0,1,2\), prescribe the signed histogram \((m,-2m,m)\) there and zero elsewhere. The [complete row-count classification](integer-midpoint-complete.md) is now exact. For radius \(R=\max|t-1|\ge3\), the minimum is \(2m+\lceil(m-1)/(R-2)\rceil\), with no side restriction or length cap. The [new uniform lower bound](uniform-midpoint.md) reduces every \(R\ge5\) to a single cut graph. A packed JavaScript replay and a separately implemented Python replay agree on all 135,607 transitions of its 7,113 reachable states. The proof combines this lower bound with the earlier all-length construction and the exact small-radius cases. It makes no claim about nonlattice menus.

## Four-ray angle menu: separate the two competitor classes

- **Nearby competitors also strictly central:** the [exact menu condition](central-only-menu.md) is that the larger cyclic cross ratio \(\lambda\) avoids \(2,3,4\). At every other ratio, degrees zero through six give a local pairwise Lipschitz inverse at every strict central reference, and six is the sharp worst-reference cutoff.
- **Nearby strict competitors need not be central:** the [exact menu classification](central-exact-angle-cutoff.md) says six suffices outside one [closed algebraic angle interval](central-connected-obstruction.md) and the three classical ratios. On that interval, seven is the sharp worst-reference cutoff. At ratios `2,3,4`, even full profiles can be exactly ambiguous near some affine-regular reference. These are menu-wise statements, not rates for every individual shape.
- The unknown closed-form endpoints obey `5/2 < L* < 2.5923 < 2.6392 < H* < 8/3`. The [degree-six obstruction](central-six-obstruction-band.md) is a pairwise inverse Hölder failure above exponent 1/3, not a full-profile ambiguity. For example, the **rational** larger ratio `13/5` has exact worst-reference cutoff seven, even though its complete profiles still determine planar convex bodies. An [alternative finite algebraic proof](central-degree-seven.md) also gives an [explicit transcendental exact-seven menu](explicit-exact-seven.md); its candidate exception list is not needed by the stronger exact classification.

For comparison, [Gardner–McMullen](https://doi.org/10.1112/jlms/s2-21.1.171) and [Gardner–Gritzmann](https://doi.org/10.1090/S0002-9947-97-01741-8) concern exact determination from full profiles; the rational and transcendental example menus already have that property. [Collowald et al.](https://doi.org/10.1007/s10444-014-9401-0) study reconstruction from directional moments with numerical examples. [Dulio et al.](https://doi.org/10.1016/j.aam.2007.06.001) treat area-distance stability using full profiles and uncertainty in directions, not these finite Hausdorff moment cutoffs. The results here concern exact finite-order local stability in the specifically stated hexagon charts; no external priority is asserted.

## Weighted atomic \(6{:}7\)

[The audited exclusions](weighted/README.md) close every five-fiber profile with two or three D views. Together with earlier exclusions, a convex-separated weighted \(6{:}7\) survivor would now have exactly one D view. These statements require distinct atomic centers and positive absolute masses, but no convex separation. They do not settle the unrestricted measurable-competitor problem.

[Verification and scope](VERIFICATION.md).
