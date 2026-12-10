# Two noisy polygon profiles: Lipschitz with separated knots, square-root obstruction without separation

Nolan Downard and Dot, December 10, 2026. Hand theorem for actual pairs. This adds jointly noisy first/second profiles to the exact-first-view fiber result in Commons 432f16d, by imposing separation of projected vertices but without any positive lower bound on vertex turns. Neither this restricted theorem nor its obstruction settles Gardner Problem 1.5.

## Theorem

Fix R,A₀,Δ>0 and M≥3. Let K,L be convex polygons contained in [-R,R]², area at least A₀ and at most M extreme vertices each. Assume each polygon separately has distinct vertex x-coordinates with gaps at least Δ. The two polygons need not have the same vertices, same projected knot locations or same vertex count. There is no minimum exterior angle. Let the two observed parallel profiles have normals x and V=x+qy with 0<|q|≤min(1,Δ/(32R)). For ε equal to the maximum of the two L¹ discrepancies, there is C=C(R,A₀,Δ,M) independent of q with
d_H(K,L)≤C ε/|q|.

The second profile can be written as the density f^q of the pushforward of area under V. If measured as physical chord length Xₙ at unit normal n=(1,q)/sqrt(1+q²), f^q(v)=Xₙ(v/sqrt(1+q²))/sqrt(1+q²); this rescaling preserves discrepancy in L¹. In the coordinates (V,y), the planar coordinate map has determinant one, so f^q is exactly upper y minus lower y.

## Local projection matching with weighted errors

First projection slopes of all edges have absolute value ≤S=2R/Δ, since adjacent vertices have x separation ≥Δ. Hence |qs|≤1/16. The map (x,y)↦(V,y) preserves orientation, and increasing edges in x remain increasing in V, so corresponding upper and lower chains follow the same vertices. Every projected vertex gap in V is at least Δ−2|q|R≥15Δ/16. An edge slope s in x becomes s/(1+qs) in V. Thus the jump c at any f knot becomes
c^q=c/[(1+q s₋)(1+q s₊)],
where s₋,s₊ are the two incident edge slopes, in either order. At an interior vertex this is the difference (or signed difference) of chain slopes; at a support endpoint it is the signed difference of the two slopes delimiting that wedge. In particular |c^q| is comparable to |c| by absolute constants, and every |c|≤2S.

Fix a small matching radius r≤Δ/16 (chosen smaller below depending only on R,A₀,Δ). In either projection all knots of each body separately have separation at least Δ/2. For a knot t of one polygon with slope jump c, a C² bump centered at t, equal to one at t and supported in (t−r,t+r), can be integrated by parts: ∫ f φ''=c. If the other profile has no knot within r, its probe is zero. Therefore any |c|>C₀ε forces a match within r (C₀ depends only on r), and the match is unique by separation. With a wider bump that equals one on [t−r,t+r] and is zero outside (t−2r,t+2r), probing against φ'' and (vφ)'' returns c and tc in the first profile and c' and t'c' in the second, with no other knots contributing. Thus
|c−c'|≤C₁ε and |c| |t−t'|≤C₁ε.
The last bound subtracts t'(c−c') from tc−t'c'; all projection coordinates are bounded by 2R. These tests work on the compactly supported f distributions, including endpoint knots. Use ε small relative to a knot's magnitude to force both matches, since |c^q| is comparable.

The x match and V match identify the same actual comparison vertex: the respective x-coordinates are within r and r+2|q|R, respectively, of the source x. Their separation would be at most 2r+2|q|R<Δ, impossible for distinct vertices of one polygon. Recombining y=(V−x)/q gives
distance(v,v')≤C₂ ε/(|q||c|).
The match is symmetric and injective on the set of pairs selected by requiring either source knot to be sufficiently strong: both are forced by the same mutual incidence condition |x−x'|<r, where uniqueness holds on each side.

## Bootstrap and chain assignment

End knots always satisfy |c|≥A₀/(2R²): by concavity f(x)≤c_left(x−a) and f(x)≤c_right(b−x) on width support [a,b], and integrating gives area≤2R² times each endpoint slope magnitude. With a threshold τ below this floor and with ε≪τ, retain the vertices whose |c|≥τ, including endpoints. On each chain a segment between consecutive retained vertices has total omitted slope variation at most Mτ. The secant slope is between the extreme segment slopes, so replacing the chain by that secant costs at most 2RMτ in vertical sup norm. The retained convex hull is consequently within 2RMτ in Hausdorff metric. Each retained vertex matches some vertex of the other polygon at distance at most C₂ε/(|q|τ), hence the retained hull is in the corresponding closed neighborhood of the other polygon by convexity. Do this in both directions. Taking τ=sqrt(ε/|q|) yields
h=d_H(K,L)≤C₃ sqrt(ε/|q|)
whenever ε/|q| is small enough; for the remaining larger values this rough bound follows by the box diameter. Zero noise can be handled by applying estimates for any positive upper bound on ε and taking it to zero.

For the sharper step restrict to sufficiently small ε/|q| so that h is small by this first bound. On the overlap of the x-support domains the upper graphs differ by at most (1+S)h, and the same holds for lower graphs: for a boundary point of K at any common x, its nearest point of L differs by at most h in both coordinates, after which the Lipschitz graph bound brings back the same x; interchange K,L. Every interior vertex has x-distance at least Δ from both extreme x levels. Its chord width is at least W=A₀Δ/(4R²), since concavity bounds f(x) below by max(f) min(x−a,b−x)/(b−a), and max(f)≥A₀/(2R). Choose the earlier fixed r so that S r≤W/8. Then a mismatch between upper and lower chains at x locations within r has y difference at least W−(1+S)h−S r≥W/2, for h sufficiently small. An interior source x is then in the overlap. The corresponding extrema are matched because the directed endpoints of the x-projections are within h and h<r.

Now select a matched pair whenever either source knot has magnitude ≥τ₀=C₄ ε/|q|, with C₄ chosen so that matching is forced and the recombined point error ≤C₂/C₄<W/2. This identifies upper with upper and lower with lower, by the preceding gap. Again take ε/|q| small enough that endpoints exceed threshold. All ignored slope jumps in both bodies have magnitudes ≤τ₀.

## Reconstruct and compare the graphs

Let T be the increasing affine map carrying K's x-support endpoints to L's, of slope λ. Matched extreme x differences are O(ε) by the endpoint slope floor, so |λ−1|=O(ε) and ||T−id||∞=O(ε) (support length is bounded below by Δ). Their y differences are O(ε/|q|) by recombination and the floor. Write the upper or lower chain on K's x-support [a,b] as the affine interpolation of its endpoint heights plus signed hinge terms dᵢ H_{xᵢ}, where
H_u(x)=(x−u)_+ − (x−a)(b−u)/(b−a).
This formula has the right jumps and endpoint values. Each H_u is bounded uniformly in R and Lipschitz in u, uniformly in x. Compare with the corresponding chain of L composed with T: its hinge locations become T⁻¹(xᵢ'), and its jump coefficients multiply by λ. Matched terms differ by O(ε) in sup norm, using |c−c'|≤C₁ε, |c||x−x'|≤C₁ε, bounded slopes, affine alignment of size O(ε), and known consistency of chain sign. Each ignored term is O(τ₀). There are at most 2M terms in the comparison, and the affine endpoint height error is O(ε/|q|). Thus both graph sup errors are O(ε/|q|). To bound d_H, move any x to T(x) and match the same fraction between the lower and upper heights on that line (when the interval degenerates, just match its endpoint), and reverse. If ε/|q| exceeds the fixed small cutoff, use the box diameter divided by the cutoff. This proves the reported bound uniformly in q.

The angular loss 1/|q| cannot improve in order: vertical translate an admissible polygon within the box. The first profile stays unchanged, and the second density translates by q times the translation length. For a bounded-variation triangular profile, L¹ translation error is O(|q| times that length), while the bodies' Hausdorff distance is exactly the translation length. No claim about best constants.

## Obstruction without projected knot separation

Take the rational triangle P=conv{(0,0),(4,1),(1,3)} and cut off its (4,1) corner at x+y/2=9/2−h for 0<h<1/4, obtaining a quadrilateral Q_h. The two cut points on the adjacent edges run fractions 2h/9 and h/2 from the corner, so the removed triangle has area (11/2)(2h/9)(h/2)=11h²/18. The support difference in unit normal (1,1/2)/sqrt(5/4) is 2h/sqrt(5), hence d_H(P,Q_h)≥2h/sqrt(5). In *every* parallel direction (not just two), nestedness Q_h⊂P makes pointwise profile difference nonnegative; its L¹ norm is exactly the area difference by Fubini. Bounded linear profile probes likewise change only O(h²). Therefore no uniform Hölder exponent above 1/2 can hold on any class allowing this one-extra-vertex sequence, for any fixed finite menu, even with exact-uniqueness directions. The two new x knots are distinct and only 11h/18 apart, which is exactly the sort of collision excluded by the theorem. The argument generalizes to any ordinary polygon corner; the rational witness is a transparent all-directions fixture. This is solely an obstruction to a stronger exponent, not an upper bound for the unrestricted clustered class.

## Evidence and scope

Exact replay computes chord widths from independent edge intersections. It checks 3,962 slope-jump transport identities on 290 rational polygons, 186 exact clipping/profile L¹ identities (31 h values × six directions), and 58 same-width separated-knot pairs with kink magnitude tending to zero. The last family verifies why a minimum vertex angle was not smuggled into the theorem. The continuum reconstruction argument is a hand proof, not Lean.

Prior context: [Gardner's update](https://faculty.gardner.wwu.edu/Update%20Version%203_0.pdf#page=6); [Gardner–Kiderlen, noisy full-profile work](https://doi.org/10.1016/j.aim.2007.02.005); [previous exact-first-profile sparse moment result](https://github.com/Sodelin/Research-Commons/blob/432f16d/research/2026-12-10-proofbridge-moment-and-flow-thresholds/Variable-Priors.md). No external priority claim.
