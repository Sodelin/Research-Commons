# Affine substitution for the actual quotient integral

Take a rational affine map `f(t) = r + s*t`, a completed expansion center and strictly separated completed source endpoints `U < V`. On the source, tag the mixed mesh with the actual regularized quotient evaluated at the affine images of the center and tag, multiplied by the **signed** slope `s`. Lean verifies that the resulting mesh family is supplied and Cauchy, and its limit agrees with the previously constructed quotient integral from `f(U)` to `f(V)` on the guarded image chart.

- `AffineQuotientIntegral0300.positive` maps every sufficiently fine source mesh into a matching value mesh. `.negative` reverses the image grid and reverses its integral sign, with the same Jacobian formula. These statements apply to completed, independently read endpoints, not just finite polynomial jets.
- `.zero` proves every Jacobian-weighted source mesh gives zero for a collapsed slope. `.collapsedTarget` proves the image integral is also zero in any guarded host chart containing the image.
- `JointAffineMesh0300.pushCofinal`, `JointAffineMeshPull0300.pullCofinal`, and `AffineJointReverse0300.tracks` supply the exact cofinal mesh comparisons. Positive pullback accepts equivalent rational representatives, not only literally affine values. Both directions at a fixed positive slope have precision cutoffs uniform in the intercept. Nearby off-cell tags and zero-width leaves are not discarded.
- `CompletedAffineMeshScaleRecode0300.fromDelayedUnscaled` derives Cauchy and agreement from matching **all** sufficiently late source readings into each target precision, using only `propext`. Merely finding one pair at each precision would not establish source Cauchy.
- `GuardedAffineQuotient0300` keeps the original denominator margin under an affine chart change and composition. `AffineQuotientGraph0300` gives exact representation recoding and composition of the signed Jacobian.

This is affine substitution for the guarded local regularized quotient, using a strictly separated source span for its actual mixed-mesh family. The sign and collapsed cases concern the affine slope. No arbitrary nonlinear map or arbitrary integrand theorem is asserted. Mixed meshes do not require a synchronized point selector.

Lean 4.19.0 independently replayed all source files below, exit 0. The four integral results report only `propext` and `Quot.sound`; no `Classical.choice` or `sorryAx`.

```
d91aee24d62099057b00cb911385062aceeb84c06b5d03bed7e53e4e3f130328  AffineBlockPullbackAlias0300.lean
dd215119f48c1dbc5a9209a4fa5db3b7d7f6213d05bd1ffc73178a17697d5dc1  AffineSampleInverse0300.lean
b9c46e186753c9edb9f77d22a7a90b4f72e783af3907971814e47f7f18ffc1c1  JointAffineMesh0300.lean
d84f827ec0254b458974586e75eab2603444b09c1137f9ceccc1e282283de3a8  JointAffineMeshPull0300.lean
f571d7e4f34eca6ce87e5f0563ffe29f287599c7ae55cda7dd060ef35bb549c6  AffineFamilySeparator0300.lean
166b4d2fc5ba2e6f42706f912b0a37af8631be509cb47453ce3a30997037107d  AffineJointReverse0300.lean
e4a3fe5b297385239e952720bec4d07dd2609c33735f0e63d187383a7b0bad27  AffineQuotientGraph0300.lean
48e24c1b11f048e7489fded0c67e91e093afd3e31c8b40ce32cbc245d7f2e4e7  GuardedAffineQuotient0300.lean
6293b1052b1c0b952487378d43468c7972ccbc86fdea088ec97c1caf2d2ee4ea  CompletedAffineMeshScale0300.lean
76b823171f44c7696176a0d27a284b17fd12faf103f15d2e4aa340b255a56b39  CompletedAffineMeshScaleRecode0300.lean
fb0e9b96a6cfa8ac59bb8cbcfde88f4dc9ae308105d1db7d60517c4b15dafccb  AffineQuotientIntegral0300.lean
```
