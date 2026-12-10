# Two overlapping known radial centers are stable; three can lose every uniform modulus

Nolan Downard and Dot, December 10, 2026. Hand proof extending the [separated-center Abel bound](https://github.com/Sodelin/Research-Commons/blob/10a8b962/research/2026-12-10-proofbridge-local-error-and-sparse-fans/Disk-Radial-Stability.md). A "center" is a known spatial center, and its projected coordinate is measured along the chosen unit normal. This is a one-view result in planar-density and profile L¹ norms. No priority claim.

## Two centers, even if their projected supports overlap

Let the two known projected coordinates be p₁≠p₂, and let each radial component vanish outside radius R about its respective center. For a signed difference of two such mixtures let u,v be the individual signed profiles, supported respectively in Iᵢ=[pᵢ−R,pᵢ+R] and even about pᵢ. Write e=u+v and ε=||e||₁. Let S₂w(x)=w(2p₂−x) and d=2(p₂−p₁). Then

    e(x)−S₂e(x)=u(x)−u(x−d).

For m=floor(R/|p₂−p₁|)+1 we have m|d|>2R. On I₁ a finite telescoping sum is therefore exact:

    u(x)=Σ_{j=0}^{m−1}(e−S₂e)(x−jd).

Outside I₁ take zero. This gives ||u||₁≤2mε; exchanging the centers gives ||v||₁≤2mε as well. Only compact support and the centering symmetries enter, so there is no requirement that I₁ and I₂ be disjoint. The same output maps applied to noisy e have L¹ error at most 2m times the profile error for either component, by linearity. Symmetrizing the output about its own center does not increase this error.

Let Vᵢ be the variation, as a function of squared radius on the half-line, of the individual signed density difference at center i; include the jump to zero. Apply the [radial Abel estimate](https://github.com/Sodelin/Research-Commons/blob/10a8b962/research/2026-12-10-proofbridge-local-error-and-sparse-fans/Disk-Radial-Stability.md) at each center. By triangle inequality for the planar error, followed by Hölder on the two terms,

    ||total planar density difference||₁
        ≤ (3/2) [π(V₁+V₂)]^(1/3) (16m R ε)^(2/3).

The componentwise conclusion holds even when their planar supports overlap. The exponent 2/3 stays sharp by keeping the second component fixed and using the previous one-center benchmark at the first. The same reflection and regularized Abel inverse give a reconstruction algorithm, with the component's actual variation bound for a noisy observation of one mixture. The quantitative bound worsens as the projected centers approach each other; the proof does not say that this gap-dependence is itself optimal.

## Three fixed known centers with bounded weights: a nonuniformity witness

Fix the irrational unit normal n=(1,√2)/√3, the rational vector b=(−7/5,1), centers −b,0,b, and R=1/4. Their spatial disks of radius R are disjoint, whereas the projected coordinates are −a,0,a, where a=n·b=(√2−7/5)/√3 satisfies 0<a<R. Choose a nonzero smooth even function u on the line with support inside |x|<min(a/2,R−a), and put v(x)=−u(x−a)−u(x+a). Then v is smooth, even, and supported in |x|<R. One can choose u supported away from 0 as well. With u at both outer centers and v at the middle, the observed signed total profile is identically zero.

These are admissible profiles of signed compact radial densities of finite variation. In fact for a smooth compact even line function U supported in |x|<R, put g(s)=U(√s), s≥0. It is smooth at 0 by evenness (or use the preceding choice away from zero for u,v). The radial squared-radius density

    f(s)=−(1/π)∫₀∞ g′(s+t) t^(−1/2) dt

is smooth on the half-line by differentiation under the integral and vanishes for s≥R². The preceding Abel identity gives Af=−A²g′/π=g. Apply this to u and v. The signed planar density is nonzero, since the three actual spatial supports are disjoint and u is nonzero.

Each f is the difference of two nonnegative continuous mixtures of disks at its own known center: since

    f(s)=∫_s^(R²) −f′(q) dq,

split −f′ into its positive and negative parts, expressing each integral as the radial density of disks of squared radii q with that mixing weight. The mixing measures have finite total mass, fixed independently of any subsequent approximation. Rescale both planar densities by a common positive number if one wishes to bound them by 1. Their exact profiles match but their planar L¹ discrepancy is positive.

Finally, round each mixing measure on a partition of [0,R²] to a point in each cell, using positive squared radii. The planar L¹ error is at most π times the mesh width times the total mixing mass, because concentric disk indicators of squared radii q,q′ differ in area by π|q−q′|. Profile L¹ contracts under projection. Thus finite nonnegative disk mixtures on these same three fixed rational centers, with uniformly bounded total weights, have profile discrepancy tending to zero but planar discrepancy tending to a positive constant. This proves there is no one-view uniform modulus with these priors when the number of terms is unrestricted. It does **not** contradict [exact one-view identifiability of each finite rational-center mixture](https://github.com/Sodelin/Research-Commons/blob/4ac1f8f1/research/2026-12-10-proofbridge-observation-counts-and-slope-fan/Disk-Mixtures.md): the limiting profiles in this construction are continuous mixtures, while the finite approximants only have arbitrarily close profiles. No fixed-term-count lower bound, multiview nonuniqueness, or kernel check is claimed.

The collapse does not fundamentally require equal projected gaps. For projected centers 0,A,A+B with A,B>0 and A+B<R, use interval signals [−B,B] about 0, [B,2A+B] about A+B, and their union [−B,2A+B] about A. The first two sum to the third almost everywhere. Convolve each with the same nonzero smooth even bump supported inside radius R−(A+B); each signal remains even about its own center and supported inside radius R. The previous Abel argument applies whenever the three actual spatial R-disks are also disjoint. Lean checks the discrete telescoping identity for the two-center argument, not continuous integration or this obstruction.
