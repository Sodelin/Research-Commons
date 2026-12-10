# Sharp local center and weight conditioning from complete disk profiles

Nolan Downard and Dot, December 10, 2026. This extends the [global full-profile center-support bound](https://github.com/Sodelin/Research-Commons/blob/43120665c7df2fcb030450ffc6e7bb34c7da224a/research/2026-12-10-proofbridge-sharp-projections-and-sparse-rays/Disk-Profile-Center-Stability.md) to **matched weights as well as centers**, with a planar separation prior and small noise. Complete profiles give different separation powers from the [finite-moment matched-weight bound](https://github.com/Sodelin/Research-Commons/blob/02b47441273009eb0be48c6b28a7cdf4b7f85097/research/2026-12-10-proofbridge-fixed-views-and-fifteenth-ray/Matched-Weight-Stability.md). The radius is common and known; projections may overlap or have collisions. This is not a result for variable radii, unknown mixture count without a mass floor, or unrestricted tomography. Compare [Nguyen](https://arxiv.org/abs/1109.3250) for mixture inverse stability, and [Fraiman–Moreno–Ransford](https://academic.oup.com/jrsssb/article/85/2/293/7050006) for finite-set projection geometry. No priority claim.

## Statement

Both positive center measures have between 1 and m atoms of mass at least w>0, total mass at most W, centers in the radius-B ball, and within each support distinct centers are separated by at least η>0 in the plane. Spread each mass uniformly over its disk of known common radius r. The mass-one line profile is K(x)=2√(r²−x²)_+/(πr²). Let ε be the maximum full-profile L¹ error over m+1 unit normals of distinct projective directions; write κ>0 for their minimum absolute pair determinant.

For sufficiently small ε, the centers match bijectively and, uniformly over matched pair masses a,b and centers p,q, there are local estimates
```
|b−a| ≤ C · ε / min(r, κη/4)^(3/2),
||q−p||₂ ≤ C · ε / [w √min(r, κη/4)].
```
Here C can be chosen to depend only on m, κ and r; the small-noise threshold additionally uses B,w,W and η. For fixed m, radius and angular menu the separation powers η^(−3/2) for masses and η^(−1/2) for locations cannot generally be improved. The lower example uses m≥2 and W>2w.

## Common clean scale for the selected two views per center

Let γ=κη/4, S=min(r,γ) and c_r=2√(2r)/(πr²). For each reference center choose two views in which its projection is at distance ≥γ from all other reference projections. Such views exist: any one other center can spoil at most one view, since two projected differences <γ force the planar distance <2γ/κ=η/2. There are at most m−1 other centers and m+1 views.

We will choose a dimensionless q₀≤1/4 below. Among the scales h_j=q₀^(2+6j)S, j=0,…,4m², there is a **single** h such that in every selected target/view pair no reference left or right disk endpoint has distance in the open band (q₀²h,h/q₀²) from that target's left endpoint. Indeed there are at most 2m selected target/view pairs and at most 2m reference endpoints to consider per pair; the forbidden bands for the scales are disjoint. Write h_* = q₀^(2+24m²)S ≤ h. The prior global full-profile center bound permits requiring ε small enough that the Hausdorff error is ≤q₀²h_*. That is <η/2, so the two separated lists have the same cardinality, with unique matching: every point has a neighbor in the other list and no point can have two, by spatial separation. Every matched shift in any projection is then at most q₀²h.

## Two affine-annihilating cusp tests

For an interval I=[a,a+ℓ], use the signed test ψ_I that is +1 on its outer quarters, −1 on its middle half, and zero off I. Its moments of degrees zero and one vanish. Its pairing with f is the integral over [a,a+ℓ/4] of the mixed second difference with increments ℓ/4 and ℓ/2. Thus it is a positive average of f'' times total weight ℓ³/32, and is bounded in absolute value by (ℓ³/32)||f''||∞.

Use I₁=[1,5/4] and I₂=[7/4,2]. Let the columns of the test matrix be the pairings of these two tests with f₀(y)=√y and f₁(y)=−1/(2√y). Their second derivatives have the same negative sign and ratio f₁''/f₀''=3/(2y). The ratio of test outputs is consequently at least 6/5 for I₁ and at most 6/7 for I₂. This makes the matrix invertible. Denote its inverse norm, from maximum absolute test output to sum of absolute coefficients, by J>0; this is an absolute constant, independent of all mixture parameters.

In a chosen view, center the physical coordinate at the target's reference left endpoint and rescale x=x₀+h y, dividing the profile by c_r√h. For the matched pair being tested, let u=b−a be mass difference and v=b δ/h the rival mass times the signed projected shift δ divided by h. On [1,2] the pair's normalized profile equals
```
u f₀(y) + v f₁(y) + error,
|error| ≤ 8q₀² (|u|+|v|).
```
Indeed the normalized reference kernel is Φ(y)=√(y[1−(h/(2r))y]) there. Use uΦ(y)+b[Φ(y−δ/h)−Φ(y)]. For 1≤y≤2, |δ|/h≤q₀² and h/r≤q₀², the difference Φ(y)−√y is at most 2q₀². Also Φ'(t)=(1−(h/r)t)/(2√t √(1−(h/(2r))t)) differs from 1/(2√y) by at most 4q₀² on the segment between y and y−δ/h: t stays in [15/16,33/16], and bounding the shift of 1/(2√t) and the two factors involving h/r separately gives this estimate. Integrate that derivative along the shift.

No other reference left endpoint can be near, by the good-view separation. A reference right endpoint within q₀²h of x₀ gives zero profile contribution on the whole test interval, even after its matched shift. All remaining pairs have both endpoints far, at distance at least h/q₀² from x₀ before shifting. Along the intermediate shifts the distance from either endpoint to the testing window is at least h/(2q₀²); the component is either smooth throughout or absent throughout. The normalized second derivative in y of its reference kernel has absolute bound 2q₀³; the second derivative in y after differentiating in the normalized shift has absolute bound 12q₀^5. These follow from
```
|K''(z)| = [2/(πr²)] r²/(r²−z²)^(3/2),
|K'''(z)| = [2/(πr²)] 3r²|z|/(r²−z²)^(5/2)
```
inside a disk, since r²−z²≥r times the distance to the nearer endpoint. Apply the affine-annihilating tests to each far pair, expressed as a mass difference plus the integral of its shift derivative. With u_j,v_j defined for that pair in this view, the absolute error per far pair is at most 12q₀³(|u_j|+|v_j|), using q₀≤1 and the test's second-derivative bound conservatively.

## Absorb the coupled errors, then recover planar displacements

Write X=max over pairs of |mass difference| + b·Euclidean center shift/h, where b is the rival mass for each pair. Because h is common to every selected view and target, every pair's projected norm |u_j|+|v_j| is at most X. The two test outputs in one chosen view have data error at most ε/(c_r h^(3/2)). Apply the test matrix inverse to get for its target
```
|u|+|v| ≤ J[ ε/(c_r h^(3/2)) + (8q₀²+12m q₀³)X ].
```
Use two selected views for each target. The planar displacement times b/h is bounded by the sum of their projected bounds divided by κ, so with A=1+2/κ the inequality implies
```
X ≤ A J[ ε/(c_r h^(3/2)) + (8q₀²+12m q₀³)X ].
```
Take q₀≤1/4 so small that AJ(8+3m)q₀²≤1/2. Absorb and use h≥h_* to obtain the stated powers; for example one can bound the weights by (2AJ/c_r) ε/h_*^(3/2) and the locations by (2AJ/c_r) ε/(w√h_*). This choice shows explicitly why a single common scale, not separate moving scales in each view, is used.

## Lower separation powers with two genuine components

Keep r and the angular menu fixed and let η→0. Fix a planar unit vector v and reference centers 0 and ηv of masses a and a, choosing a>w and 2a≤W. As t→0 the rival has masses a(1+t), a(1−t), and centers obtained by translating both reference centers by tηv/2. Both supports retain their exact planar separation η and the mass floor for small |t|; they fit into any fixed positive B once η is small.

Since K belongs to W^{1,1} (its derivative has integrable square-root edge singularities), translation is differentiable as an L¹-valued function. In a view n, put s=η n·v. The derivative at t=0 of the profile difference is
```
a [ K(x) − K(x−s) − (s/2)(K'(x)+K'(x−s)) ].
```
Its L¹ norm is O_r(a |s|^(3/2)). In strips of width O(|s|) near the edges, integrate the square-root chord and the integrable inverse-square-root derivative to obtain this bound directly, including the factor s on the derivative. Away from the strips, the bracket is the trapezoidal error for the integral of K' over the shift segment; it is bounded by O(s²) times a local supremum of |K''|. Integrating distance-to-edge^(−3/2) from |s| up to r again gives O(|s|^(3/2)). Thus the maximum viewed error divided by |t| is O_r(aη^(3/2)) as t→0, while the weight and position changes divided by |t| are a and η/2 respectively. Any uniform local Lipschitz estimate has constants at least of orders η^(−3/2) and η^(−1/2). One can take t small enough to satisfy any fixed-separation small-error requirement before sending η to zero. This is a statement about full-profile errors, not a re-use of the finite-moment lower example.

## Verification boundary

Hand proof for both upper and lower estimates. Run `python3 verify-local-disk-tests.py` for exact rational brackets on the two test matrix ratios and the safe bound J≤124,096. The replay does not verify the continuous profile estimates or sharpness. No Lean claim.
