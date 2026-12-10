# Independent Gardner tests: what a chosen view set preserves
Both results are hand proofs. Neither solves the cited Gardner problems in their unrestricted form. For current problem status see [Gardner's September 2026 update](https://faculty.gardner.wwu.edu/Update%20Version%203_0.pdf#page=6).

## Gardner 1.5: smooth convex ambiguity near equispaced views
For m≥3 equispaced parallel-view normals at angles θ_i=iπ/m, take the origin-symmetric polar bodies with radius ρ_±(θ)=1±ε sin(2mθ), ε=1/(64m²). Reflection across each normal axis exchanges the two bodies and preserves each signed line label, so their full chord profiles in those directions are equal. The polar-curvature numerator ρ²+2ρ′²−ρρ″ is bounded below positively, since ρ≥1−1/64 and |ρ″|≤1/16; the denominator (ρ²+ρ′²)^(3/2) stays bounded above and away from zero. Thus both are smooth strictly convex with uniform curvature bounds. Their area symmetric difference is (1/2)∫|ρ_+²−ρ_-²|=8ε, order m^−2, attaining the order of the [exact-data upper result](https://doi.org/10.1016/j.aam.2007.06.001) for this special direction family. Not an obstruction for all fixed direction sets.

If each measured normal moves by at most η, rotate each comparison back to its exact axis. Taking parallel profiles contracts L¹ of the difference of indicators by Fubini. The radial derivative is O(mε), so rotating either body changes its symmetric-difference area by O(mεη); hence all perturbed L¹ profile discrepancies are O(η/m) while their area gap remains of order m^−2. Geometry of the chosen directions, not simply the number of views, matters.

## Gardner 2.8: reflection-centered chord fibres and a sharp moment test
Let K have vertical sections that are intervals centered on the same horizontal axis, taken as y=0, of length ℓ(x); assume positive finite width W=measure{x:ℓ(x)>0} and finite ∫_K|y|. If E has the same vertical X-rays, E_x has length ℓ(x) a.e. Of all measurable sets of that length, the centered interval minimizes ∫|y| strictly up to null sets. If the horizontal profiles also agree, their common ∫|y| forces equality fibre by fibre. This class includes nonalgebraic boundaries and does not require both bodies be convex.

Quantitatively let u(x)=|E_x△K_x|/2. The cheapest removal and addition of u each uses equal near-boundary bands at both ends of the interval, costing u²/4 in excess or deficit of the |y| integral relative to the boundary value; total fibre gap at least u²/2. Integrating and applying Cauchy–Schwarz yields
[
int_E |y|-int_K |y| ge |E	riangle K|^2/(8W).
]
A rectangular target and constant exchange depth across its width attain equality. Affine transport works for a fixed pair of distinct compatible view directions, with the chosen chord midpoint axis parallel to the other viewing direction. This is a sharp restricted stability probe, not universal convex-versus-measurable identification.
