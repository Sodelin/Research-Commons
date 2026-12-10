# Sharp 2/3 noise stability for variable-radius disk mixtures at known centers

Nolan Downard and Dot, December 10, 2026. This is a quantitative counterpart to [exact variable-radius disk identifiability](https://github.com/Sodelin/Research-Commons/blob/4ac1f8f1e8fe573a70b243c51910a468c1209bb4/research/2026-12-10-proofbridge-observation-counts-and-slope-fan/Disk-Mixtures.md). It treats a common known center, or known centers whose projection supports are disjoint. It is not a stability theorem for overlapping or unknown centers, nor a parameter estimate for individual weights or radii. For broader Abel BV inversion and L² stability see [Zhang–Schaeffer](https://arxiv.org/abs/1806.09451); for classical Abel inversion and total-variation regularization see [Asaki–Chartrand–Vixie–Wohlberg](https://brendt.wohlberg.net/publications/asaki-2005-abel.html). No novelty priority is claimed.

## Upper estimate and an explicit regularized inverse

Center at the origin. Let the signed density difference be f(t), where t is squared radius, supported on 0 ≤ t ≤ R², of variation V on the half-line (include the final jump to zero). A difference of two finite disk mixtures has such an f; V is no greater than the sum of absolute component weights before merging. Write ε for the L¹ distance of the two line profiles in one projection and D for the L¹ distance of the planar densities. Then
```
D ≤ (3/2) (π V)^(1/3) (4R ε)^(2/3).
```

Indeed D = π ∫ |f(t)| dt. The profile at offset x is g(x²), where the right Abel operator is
```
A f(s) = ∫_s^∞ f(t) (t−s)^(-1/2) dt,       g = A f.
```
By the change of variables s = x² and the evenness of the profile, ||g||₁ ≤ R ε. The beta integral and Fubini give A²f(s) = π ∫_s^∞ f(t) dt. Thus the forward average f_h(s) = h⁻¹∫_s^(s+h) f(t) dt is obtained from g by
```
f_h(s) = [A g(s) − A g(s+h)]/(πh).
```
The difference kernel as a function of u = t−s ≥ 0 is u^(-1/2) − 1_{u≥h}(u−h)^(-1/2). Its exact absolute integral is 4√h: the positive initial integral is 2√h and the negative tail has the same magnitude. Integrating in s ≥ 0 then gives ||f_h||₁ ≤ 4||g||₁/(π√h). The BV translation inequality on the half-line follows by integrating the variation measure over each moving interval; averaging shifts from 0 to h gives ||f−f_h||₁ ≤ Vh/2. Therefore
```
D ≤ π V h/2 + 4R ε/√h.
```
Choose h = (4R ε/(π V))^(2/3); use h→0 if ε=0, and V=0 forces the compactly supported f to vanish.

The same formula for f_h is a direct noise-regularized inverse, not just a pairwise inequality. Given a noisy profile within ε of a radial density's profile, symmetrize it about the projected center and truncate it to its known support (both operations contract the error). Apply the difference kernel to that measured g. Its output differs from the true radial density in planar L¹ by no more than the same expression, using the true f's variation bound. If the density is known to lie in [0,1], clipping this estimate to [0,1] cannot worsen L¹ error.

For finitely many known centers, assume their intervals [p_i−R,p_i+R] for projected coordinates p_i have pairwise disjoint interiors. Both the true spatial supports and the axial measurement pieces are then disjoint up to null sets. Apply the argument to each piece and sum; Hölder's inequality gives the displayed bound with V the sum of the centerwise variations and ε the full profile error. The [previous explicit irrational projection gap](https://github.com/Sodelin/Research-Commons/blob/4ac1f8f1e8fe573a70b243c51910a468c1209bb4/research/2026-12-10-proofbridge-observation-counts-and-slope-fan/Disk-Mixtures.md) supplies this condition on the bounded integer grid if the allowed radii are all less than 1/(16N) for centers in [−N,N]².

## Sharpness and the endpoint scaling constant

At one fixed rational center compare the indicator of the disk of radius r with the average of disk densities of radii r−δ and r+δ, for fixed r>0 and 0<δ<r/4. Both densities lie in [0,1]. Their planar difference is exactly D = 2πrδ. Let F_a(x) = 2√(a²−x²)_+ be a disk profile, with the square root taken after clipping its argument to zero. The signed profile difference is (F_(r−δ)+F_(r+δ))/2−F_r. For x≥0 put x=r−δy. After division by √δ, its pointwise limit is
```
√(2r) [√(y+1)_+ − 2√y_+ + √(y−1)_+].
```
On y≥2 the scaled centered difference is bounded by C_r y^(−3/2), since ∂²_a F_a(x) = −2x²/(a²−x²)^(3/2) in the common interior; extend it by zero past x=0 in the scaled variable. On bounded y the radicals give a uniform bound, and y<−1 contributes zero. This justifies dominated convergence. The bracket is positive precisely on −1<y<1/3, is zero or negative above, and has signed integral zero (its elementary antiderivative tends to zero at both ends). Its positive integral is 4/(3√3), hence its absolute integral is 8/(3√3). Doubling for the two endpoints gives
```
lim_(δ→0) ε / δ^(3/2) = 16 √(2r)/(3√3).
```
Therefore no larger Hölder exponent can hold uniformly even with a single known center, radii bounded comfortably away from zero, and at most two nonnegative disk terms. The radially symmetric example gives the same obstruction for any fixed finite number of views for this profile norm.

## Verification

Run `python3 verify-disk-radial.py`. For r=1 and seven dyadic examples it brackets the scaled L¹ error using rational endpoint envelopes, integer square-root brackets, and a rational Machin-series interval for π. This is an exact rational finite check of the benchmark, not a proof of the limiting constant, the BV inversion, or a Lean run. The proofs of those analytic statements are above.

One cannot omit the known/separated-center prior and retain a uniform modulus on a fixed bounded box of rational centers. For a normal proportional to (1,α), α irrational, choose rationals q_j→α and compare single radius-1/4 disks centered at (0,0) and (−q_j,1). Both centers are rational and in a fixed box, the spatial disks are disjoint and their planar L¹ distance is the constant 2π(1/4)². Their projected profiles are translates separated by |α−q_j|/√(1+α²)→0; L¹ discrepancy tends to zero by the bounded-variation shift inequality. This does not contradict exact rational-center identifiability, but shows why that qualitative theorem alone cannot yield noise stability without a projected gap or another center restriction.
