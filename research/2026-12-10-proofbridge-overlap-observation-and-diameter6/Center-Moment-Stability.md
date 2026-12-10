# Sharp moment order and center stability for known-radius disk mixtures

Nolan Downard and Dot, December 10, 2026. This addresses uncertainty in the **centers**, with a fixed known common radius, complementary to the [known-center, unknown-radius Abel result](https://github.com/Sodelin/Research-Commons/blob/10a8b9623d972e04943f2e737ce24e30d929d9c0/research/2026-12-10-proofbridge-local-error-and-sparse-fans/Disk-Radial-Stability.md). Centers may be arbitrary real points and their projected disks may overlap. This is not a general measurable-set uniqueness or stability claim. Compare [Fraiman–Moreno–Ransford's quantitative Heppes theorem](https://academic.oup.com/jrsssb/article/85/2/293/7050006) for unblurred projections of finitely supported measures; here the observations are finite moments of blurred profiles, with a support metric rather than total variation on centers. No priority claim.

Let μ and ν be positive center measures with 1 to m distinct atoms each after merging, centers in the closed ball of radius B, and each atom of mass at least w>0. Spread each mass uniformly over the disk of known common radius r>0 centered at that atom; thus its planar contribution is its mass times 1/(πr²) times the disk indicator, even if disks overlap. Fix m+1 unit normals n_i with distinct projective directions, and put κ = min_(i≠j) |det(n_i,n_j)| > 0. Let e be the maximum absolute difference of observed raw line-profile moments of degrees 0 through k = 2m−1 in those views.

**Claim.** With M = max(1,B) and the explicit coefficient constant C below,
```
Hausdorff(supp μ, supp ν) ≤ (8M/κ) (C e/w)^(1/(2m−1)).
```
In particular, zero error determines the centers **and weights**. The moment order and exponent are sharp for this moment-only observation, even with degree ≤ k data in every direction on the lower-bound examples. If the whole profiles are supplied and their maximum viewwise L¹ error is ε, use e ≤ max(1,B+r)^k ε. This gives a full-profile upper bound, **not** a claim that its exponent is sharp for full profiles.

## Define an inverse test for the disk blur

A mass-one disk projects to the even one-dimensional probability kernel
```
K_r(u) = [2/(πr²)] √(r²−u²) for |u|<r, and zero otherwise.
```
Let M_j be its jth raw moment; the odd ones vanish, and M_(2j) = Catalan(j)·r^(2j)/4^j by substituting u = r sin θ and using the beta integral. Define a linear blur T(P)(p) = ∫ P(p+u) K_r(u) du. It is triangular with diagonal 1 on polynomials. Explicit polynomials T_0=1 and
```
T_j(x) = x^j − Σ_(h=1)^j binom(j,h) M_h T_(j−h)(x)
```
satisfy T(T_j)(p)=p^j by induction. Put C=max_(0≤j≤k) ||T_j||_coeff, where ||·||_coeff sums absolute monomial coefficients. If a test polynomial Q has degree ≤k and coefficient norm ≤1, its inverse test R is the corresponding linear combination of T_j, with ||R||_coeff ≤ C, independent of either mixture and direction. Thus in every view
```
| ∫ Q(p) d((n_i·)_#(ν−μ))(p) | ≤ C e.
```
Indeed the left-hand test equals the pairing of R against the measured profile difference. This uses no division by center separation and no assumption of disjoint projected supports.

## A sign test and two matching views

Fix a rival center b and one view n. Let δ be the distance from its projection p=n·b to the set of reference projections. If δ=0 there is nothing to bound. Otherwise in the signed projected difference ν−μ, after merging and removing zero-mass sites, the mass at p is positive and at least w. Sort the remaining sites. Between each successive pair of opposite signs, place a root at their midpoint. There are at most 2m−1 roots; let Q be the product of the factors (x−s)/(2M) over those roots, with overall sign chosen to match the sign at the first site. Q then has the sign of every nonzero mass. Each factor has coefficient norm at most (1+B)/(2M)≤1, so the complete product also has norm ≤1.

The root intervals have no site in their interiors, so each lies wholly on one side of p, possibly with p as endpoint. One endpoint has negative mass and is necessarily a reference projection, at distance at least δ from p. Each midpoint is therefore at least δ/2 from p. Since δ/(4M)≤1 and there are at most k roots,
```
C e ≥ ∫ Q d((n·)_#(ν−μ)) ≥ w |Q(p)| ≥ w[δ/(4M)]^k.
```
Use the resulting projected error bound in all m+1 views. Two views must choose the **same** reference center a for b. For those views both |n_i·(b−a)| and |n_j·(b−a)| are at most 4M(Ce/w)^(1/k). Inverting the two unit-normal rows gives ||b−a||₂ at most twice that quantity divided by κ (the two columns of the inverse have norm 1/|det|). Repeat with μ and ν exchanged to obtain the Hausdorff estimate.

At e=0 the supports coincide. For each center a, at most m−1 projective directions can merge it with another center, one per other center. In one of the given directions a is therefore a singleton projected site. A polynomial of degree at most m−1 taking value one there and zero at the other distinct projected sites isolates its weight. Its blurred inverse is determined by the same triangular formula. This proves exact weight agreement and gives a finite test once centers are known.

## Both the exponent and order are necessary for moment observations

Fix a unit line direction v and put atoms at jh v, j=0,…,k, with k=2m−1, h>0 small. Use the weights binom(k,j) times a fixed positive scale, assigning even j to one mixture and odd j to the other. Both have m centers, all inside any fixed ball B>0 once h is small enough, and a fixed mass floor. If desired the scale can make their disk densities at most one, uniformly in h. Their center supports have Hausdorff distance h. The signed difference of their projected moments is an alternating k-th finite difference of a polynomial in j. All degrees below k cancel, even after the common chord blur, because blur preserves polynomial degree. At degree k its absolute value is scale·k!·|h n·v|^k; the lower-degree terms contributed by blurring vanish. This holds in every direction. Thus all directions with maximum degree k−1 still do not identify the centers, and no uniform exponent larger than 1/k can hold for degree-k finite moment noise. It does not imply such a lower bound for complete profile noise.

## Replay

Run `python3 verify-center-moments.py`. Exact rational arithmetic checks triangular kernel inversion through degree 15, sign-root isolation on a finite integer cloud, and the sharp alternating construction in six rational view coordinates for m=1,…,8. These checks do not stand in for the proofs above. No Lean or numerical optimization is claimed.
