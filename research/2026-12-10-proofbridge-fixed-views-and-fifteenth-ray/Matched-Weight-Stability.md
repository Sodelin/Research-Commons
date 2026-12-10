# Local Lipschitz recovery of disk centers and weights with planar separation

Nolan Downard and Dot, December 10, 2026. This extends the [global center-support moment bound](https://github.com/Sodelin/Research-Commons/blob/b4197fb05687f18c4a1094428c4ba4449bc05038/research/2026-12-10-proofbridge-overlap-observation-and-diameter6/Center-Moment-Stability.md) from zero-noise weight identifiability to joint noise stability under a planar separation prior. The disk radius is common and known. No view needs to separate all projected centers; overlapping disks are allowed. The deterioration powers below are the ones known in one-dimensional Prony stability; see [Akinshin–Goldman–Yomdin](https://arxiv.org/abs/1701.04058) and [Batenkov–Yomdin](https://doi.org/10.1137/110836584). What is used here is a direct angular isolation argument and polynomial testing through the known disk blur. No priority claim.

Both center measures have 1 to m atoms of mass at least w>0, centers in the radius-B ball, and within **each** support distinct centers are at least η>0 apart. As in the preceding result each atom is spread uniformly over the common-radius disk of total mass equal to that atom. Use m+1 fixed unit normals with distinct projective directions, κ their smallest absolute pair determinant, k=2m−1, and e the maximum absolute difference of measured raw moments of degrees 0 through k. Let M=max(1,B) and let C be the maximum monomial-coefficient L¹ norm of the degree ≤k inverse chord polynomials from the preceding result. Thus any degree ≤k test of coefficient norm at most one on the projected center measures pairs with their difference by at most Ce.

Put γ=κη/4 and suppose
```
(Ce/w) < (κ γ/(32M))^k.
```
Then the supports have the same number s of atoms and a unique nearest-neighbor matching. Let d=2s−2 and τ=γ/(4M). For each matched pair of centers a,b and their masses A,B_b, respectively,
```
||a−b||₂ ≤ [4M C/(κ w τ^d)] e,
|A−B_b| ≤ [C/τ^d] [1+(4Md/γ)(3/2)^d] e.
```
No upper mass bound is assumed. With fixed B,r,m and angular menu, the powers in spatial separation are η^(−(2m−2)) for locations and η^(−(2m−1)) for weights in the worst case. These powers are necessary for finite-moment local Lipschitz conditioning, not shown necessary for full profiles. Full profile L¹ errors can still supply the moment upper bound by the earlier support cutoff.

## Proof: two good views per atom and two matched tests

The global center theorem gives Hausdorff distance h ≤ (8M/κ)(Ce/w)^(1/k) < γ/4 ≤ η/16. From each support, every point has a neighbor in the other within h. Such a neighbor is unique, and no two points can share one, since a within-support distance would then be at most 2h<η. The edges of distance at most h therefore form a bijection; in particular the cardinalities really are equal, without assuming this beforehand.

Fix a reference center a. Any other reference center a_j can have |n·(a−a_j)|<γ in at most one of these views: two such views would give Euclidean distance less than 2γ/κ=η/2 by the elementary two-row inverse estimate. At most s−1 of the m+1 views are spoiled in this way. Thus at least two views separate the projected a from all other reference sites by at least γ, even if other pairs collide. In one such view let p=n·a and q=n·b. For all other paired centers denote their projected coordinates by p_j,q_j and set
```
P(x) = product over j≠a of [(x−p_j)/(2M)] [(x−q_j)/(2M)].
```
The factors and (x−p)/(2M) all have coefficient L¹ norm at most one, since the centers project inside [−B,B]. Thus P and Q=(x−p)P/(2M), of degrees d and d+1≤k, are both admissible tests. All roots of P are at distance at least γ−2h>γ/2 from the entire segment between p and q; hence |P(p)| and |P(q)| are at least τ^d. The tests vanish on both reference and rival copies of every other center, including in the presence of projected multiplicities elsewhere. Their pairings give exactly
```
|B_b P(q)−A P(p)| ≤ Ce,
B_b |q−p| |P(q)| ≤ 2M C e.
```
The second inequality controls each good projected position; use B_b≥w and invert two good views to get the location bound.

For x on [p,q], each factor magnitude in P(x) is at most 1+2h/γ < 3/2 times the matching factor magnitude in P(q). Also |P'(x)|≤(2d/γ)|P(x)| by the product derivative with no root in the segment. Therefore
```
|P(q)−P(p)| ≤ |q−p| |P(q)| (2d/γ)(3/2)^d.
```
Combine the two tested inequalities so B_b cancels: the weight difference times |P(p)| is at most Ce plus B_b times this last bound. Divide by |P(p)|≥τ^d to get the stated weight estimate. The empty product when s=1 is one and the derivative term is zero.

## Matching lower powers from a confluent perturbation

Fix s=m≥2 and k=2s−1. Let ℓ_i be the Lagrange basis of the integers i=0,…,s−1, let β_i be the square of its leading coefficient, and let α_i=−2ℓ_i'(i)β_i. For any polynomial F of degree at most k, its top coefficient is
```
[x^k]F = Σ_i [α_i F(i)+β_i F'(i)].
```
Indeed the Hermite interpolation bases for the values and derivatives are (1−2ℓ_i'(i)(x−i))ℓ_i(x)^2 and (x−i)ℓ_i(x)^2. They have the required values and slopes and degree at most k, so the unique Hermite interpolant equals F. In particular some α_i is nonzero (ℓ_0'(0)=−Σ_(j=1)^(s−1)1/j), and each β_i>0.

Fix a unit vector v. At scale ρ>0 the reference nodes are ρ i v with weight 1. For a small perturbation parameter t, take rival weights 1+tα_i and nodes ρ(i+tβ_i)v. They have positive weights bounded away from zero and both supports are separated by at least ρ/2 for sufficiently small |t|. If necessary, uniformly rescale the weights to meet any fixed mass floor. Use ρ small enough to fit the same fixed ball. In a view n the derivative at t=0 of the jth measured moment is the Hermite functional above applied to F(x)=T(X^j)(ρ(n·v)x), where T is the known chord blur and T(X^j) is monic of degree j. This derivative is zero for j<k and equals (ρ n·v)^k for j=k, up to the fixed common mass scale. For the fixed menu at least one view has n·v≠0. Consequently e/|t| tends to a fixed nonzero angular factor times ρ^k, while the largest weight and location changes divided by |t| tend to positive constants times 1 and ρ, respectively. Sending t→0 before ρ→0 proves the necessary Lipschitz-constant powers ρ^(−k) and ρ^(−(k−1)). In particular the examples can satisfy arbitrarily stringent small-error thresholds at every separation scale. This is a lower bound for the specified moment observation, not a claim about complete blurred profiles.

## Replay

Run `python3 verify-matched-weights.py`. Rational arithmetic replays exact inversion tests and angle-selective inequalities on matched overlapping-projection examples, and verifies the Hermite top-coefficient identity and its blurred moment derivatives on integer nodes. This does not replace the finite-dimensional or geometric arguments above. No Lean or numerical solver run is claimed.
