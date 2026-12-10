# Sharp 2/3 stability of disk centers from full line profiles

Nolan Downard and Dot, December 10, 2026. This is a full-profile result, not the [previous sharp finite-moment result](https://github.com/Sodelin/Research-Commons/blob/b4197fb05687f18c4a1094428c4ba4449bc05038/research/2026-12-10-proofbridge-overlap-observation-and-diameter6/Center-Moment-Stability.md), nor the [known-center Abel result for variable radii](https://github.com/Sodelin/Research-Commons/blob/10a8b9623d972e04943f2e737ce24e30d929d9c0/research/2026-12-10-proofbridge-local-error-and-sparse-fans/Disk-Radial-Stability.md). Here the common radius is known and the centers are unknown; there is no spatial or projected separation assumption. Compare [Fraiman–Moreno–Ransford](https://academic.oup.com/jrsssb/article/85/2/293/7050006) for the geometric Heppes mechanism with unblurred data, and [Nguyen](https://arxiv.org/abs/1109.3250) for the broader problem of quantitative inverse estimates for mixing measures. Weight stability, variable radii, and unrestricted tomography remain outside this result. No priority claim.

Both mixtures have between 1 and m positive center atoms, with each mass at least w>0 and each **total** mass at most W. Their planar centers lie in a common ball of radius B>0. Each atom is spread uniformly over the disk of known common radius r>0 with that atom's total mass. The mass-one line profile is
```
K(x) = [2/(πr²)] √(r²−x²)_+.
```
Take m+1 unit normals in distinct projective directions, κ their minimum absolute pair determinant, and ε the maximum L¹ profile error across these views. Define
```
q = min(1/4, √(w/(3072 W))),   c_r = 2√(2r)/(πr²),
L = (c_r w/768) q^(3+36m) min(1,r/(2B))^(3/2).
```
Then the Hausdorff distance between the two planar center supports is at most
```
(2/κ) (ε/L)^(2/3).
```
The constant is explicit but deliberately loose. For m≥2 and W≥2w the exponent is sharp, even with exactly two atoms per mixture and any fixed finite number of views.

## Explicit one-view estimate by a clean endpoint scale

Work in one projected coordinate; after merging atoms the mass floor is still w. Let b be a rival projected center at distance δ>0 from all reference projected centers, and x₀=b−r its left endpoint. Set s=min(δ,r). At most 4m disk endpoints occur between the two lists, counting both ends. Among the 4m+1 scales h_j=q^(2+6j)s, j=0,…,4m, some h has no endpoint at a distance in the open band (q²h,h/q²) from x₀, since those bands are disjoint. Endpoints on the boundaries may be assigned to the near (≤q²h) or far (≥h/q²) categories respectively.

On the scale x=x₀+h y consider the signed test ψ(y) equal to +1 on [1,5/4] and [7/4,2], −1 on [5/4,7/4], and zero elsewhere, ignoring interval endpoints. The test has norm at most one and annihilates affine functions. For a twice differentiable function f on [1,2] its pairing is the integral over t∈[1,5/4] of f(t)+f(t+3/4)−f(t+1/4)−f(t+1/2). This is a double integral of f'' with increments 1/4 and 1/2. Thus the absolute pairing is at most ||f''||∞/32. In particular (√y)''≤−1/12 there, so ∫ψ(y)√y dy≤−1/384.

Normalize the profile of each component, apart from its mass, by c_r√h. Classify it as follows.

- A **near left endpoint** has relative offset l=(left−x₀)/h with |l|≤q². The profile on the test interval is √(y−l)·√(1−h(y−l)/(2r)). Its difference from √y is at most 3q² uniformly: the shift of the first root costs at most q² and 1−√(1−a)≤a with a=h(y−l)/(2r), h/r≤q² and 1≤y≤2. Every such term is from the rival, because all reference left endpoints have distance at least δ from x₀. The center b gives at least w total near-left mass.
- A **near right endpoint** has no contribution on the test interval, which lies strictly to its right. No component can have both endpoints near, since they are 2r apart.
- With **both endpoints far**, the component is either absent throughout the test interval or smooth throughout it, with distance d from either endpoint at least h/(2q²). For points inside the support, writing z=x−p for its offset from the component center p, we have r²−z²≥r d. Its normalized second derivative in y is therefore at most (h/d)^(3/2)/√2≤2q³ in absolute value, by differentiating K twice. Its paired absolute contribution per unit mass is at most q³/16.

Let G be rival minus reference normalized profile on this window. The near-left leading terms have ∫ψG≤−w/384 before errors. The errors are bounded by 3Wq²+2Wq³/16≤4Wq²≤w/768. Thus the absolute pairing is at least w/768. In physical coordinates this yields
```
||profile_ν−profile_μ||₁ ≥ (c_r w/768) h^(3/2) ≥ L δ^(3/2),
```
using h≥q^(2+24m)s and s≥δ·min(1,r/(2B)). This proves a directed projected center bound (ε/L)^(2/3), and exchanging the mixtures proves it in both directions. In the plane, for any rival center, choose a nearby reference projection in each of the m+1 views using this bound. At least two views choose the same reference center; invert their two unit-normal rows, whose inverse columns have norms 1/|det|. This gives the factor 2/κ in the asserted Hausdorff bound.

## Independent check of the mechanism by blow-up

A compactness proof of the power, without the explicit constant, also shows why opposite endpoint orientations cannot conceal the uncertainty. If a sequence of one-view counterexamples had errors ε_j=o(δ_j^(3/2)) and δ_j bounded below, compactness of the finite atom lists with bounded weights and centers would give a limiting rival atom still missing from the reference. Kernel translates are L¹-continuous. Equality of the limiting profiles is impossible: after merging equal centers, the first left endpoint of a nonzero finite signed translate sum contributes alone for a short interval. Thus it remains only to consider δ_j→0.

Rescale about the selected rival left endpoint x_j=b_j−r by x=x_j+δ_j y and divide the difference profile by √δ_j. Pass to a subsequence so the weights and all scaled endpoints converge, allowing ±∞ for endpoints. On any fixed compact y interval, a term with a finite scaled left endpoint converges uniformly to a multiple of √(y−l)_+; a finite scaled right endpoint gives √(u−y)_+. Both endpoints of one disk cannot stay finite. If both scaled endpoints diverge, the term is eventually zero there or its second derivative on this rescaled interval tends uniformly to zero by the same distance estimate. Subtract its affine Taylor polynomial on that interval in the latter case. The sum of far terms therefore equals an affine function plus o(1) uniformly, even when its individual Taylor coefficients grow.

The rescaled difference tends to zero in L¹ on each fixed interval, because its L¹ norm is at most ε_j/δ_j^(3/2). The finite-endpoint terms have a uniform limit G. On [−1,1] the aggregate affine term has bounded L¹ norm; if it is a_j+b_j y, its two coefficients are bounded by integrating it against 1 and y respectively. A subsequence therefore converges to an affine function and forces G to be affine. But the coefficient of √y on the right at y=0 is positive, at least c_r w: the chosen atom survives, any other left endpoint there also comes from the rival, and a reference left endpoint stays scaled distance at least one away. Right endpoints at 0 are identically zero on the right, and all terms with endpoint unequal to zero are smooth near 0 on that side. Hence [G(y)−G(0)]/√y has a positive right limit, impossible for an affine function. This establishes the same power with a compactness constant.

## Sharpness with two genuine centers on both sides

Fix a unit vector v, and for small h>0 use reference centers at ±h v and rival centers at ±3h v, all masses equal to w. The total mass 2w is allowed when W≥2w, and the planar Hausdorff distance is 2h. In each view the two profiles are symmetric shifts of K by q₀=h(n·v) and 3q₀. Near the endpoints, strips of width O(|q₀|) have amplitude O(√|q₀|). Outside those strips, subtract the unshifted K from each symmetric average and use its centered second difference, bounded by O(q₀²) times the supremum of |K''| over the relevant shift window. The integral of that bound is O(|q₀|^(3/2)), because |K''| is at most a constant times distance-to-edge^(−3/2) and stays smooth away from the endpoints. Thus the max viewwise error is O(h^(3/2)). For a view with n·v≠0 the outer interval from r+|q₀| to r+3|q₀| has only the outer rival disk contributing and gives the matching lower bound Ω(|q₀|^(3/2)) by direct integration of its square-root edge. This proves the sharp center-support power for full profiles. It does not give a lower bound for the weights. In the single-center-per-side case the zeroth and first moments directly give local linear location control, so the sharpness example genuinely uses two centers.

## Verification boundary

Hand analysis only: no numerical or Lean check, and no general stability claim for variable radii or arbitrary sets. The clean-scale certificate explains the explicit constant; the separate compactness proof checks the obstruction in an intrinsic scaling limit.
