# Sharp d-ray calibration for oriented simplices, including the exact degenerate noise alternatives

Fix any oriented nondegenerate \(d\)-simplex \(P\), \(d\ge2\), and restrict competitors to positive-volume simplices. The sharp number of fixed **actual normalized projection normals** at this reference is \(d\). Choose the \(d\) normals signed toward the opposite apex perpendicular to \(d\) distinct facets (each unit normal pointing from its facet toward its opposite vertex). In each of these directions just moments \(1,2,3\) suffice globally at \(P\); even complete normalized profiles in fewer than \(d\) normals never suffice. This is an actual-ray result, separate from the two calibrated mixed polynomial summaries.

This finite ray menu has sharp local pointwise square-root stability. Without a volume floor, the global noisy conclusion is instead square-root distance to a finite explicit set of reference-coordinate block simplices, including lower-dimensional limits. This distinction also explains why exact orientation recovery does not imply a local pairwise inverse.

## 1. Sharp one-dimensional skew extremum

Write \(n=d+1\). For a centered simplex marginal let \(a_i\) be its vertex levels with \(\sum a_i=0\) and \(S=\sum a_i^2>0\). Its second and third moments are respectively \(S/[n(n+1)]\) and \(2p_3/[n(n+1)(n+2)]\), where \(p_3=\sum a_i^3\). At fixed \(S\) the maximum of \(p_3\) is attained exactly by one high level and \(n-1\) equal low levels. Indeed Lagrange multipliers on the mean-zero sphere give \(3a_i^2=\lambda+\mu a_i\), hence at most two levels. If \(k\) attain the high level, the normalized cube sum is
\[
p_3/S^{3/2}=\frac{n-2k}{\sqrt{n k(n-k)}},
\]
strictly decreasing for \(1\le k<n\). Thus \(k=1\) is the unique maximum pattern up to a permutation. It is the precise pattern realized by a direction perpendicular to a facet toward its apex.

For stability, fix the scale \(S\) and write a near-maximizer as \(a=a^*+v\) with \(a^*=(A,B,\ldots,B)\), \(A>B\), \(\sum v_i=0\) and \(a^*\cdot v=-\|v\|^2/2\). Then \(v_1=O(\|v\|^2)\) because \((A-B)v_1=a^*\cdot v\), and
\[
p_3(a)-p_3(a^*)=-\tfrac32(A-B)\|v\|^2+O(\|v\|^3).
\]
Indeed \((a_i^*)^2=(A+B)a_i^*-AB\), so the linear expansion term is \(-3(A+B)\|v\|^2/2\), whereas the quadratic term is \(3B\|v\|^2+O(\|v\|^4)\). Compactness of the sphere first puts small-gap arrays near some maximizer, and this expansion then gives the square-root rate. No higher-order root multiplicity loss occurs.

## 2. Calibrated pairing and exact lower direction count

The \(d\) chosen normals are independent: in the simplex's affine barycentric coordinates they are nonzero multiples of the gradients of any \(d\) distinct barycentric coordinates. Work in their invertible coordinate chart. In each row the mean and variance fix location and scale, and the reference cubic is exactly at the positive skew maximum, so matching moments \(1,2,3\) forces one unique high level and \(d\) equal lows. A positive-volume simplex must assign these \(d\) high levels to different vertices. Otherwise fewer than \(d+1\) distinct coordinate vectors exist (each non-base vertex carries at least one of the exceptional high entries). The unique admissible set is the base all-low point and \(d\) points each raising a different coordinate to its specified high. This is exactly \(P\).

With fewer than \(d\) normals their common null subspace is nonzero. An invertible anisotropic stretch which is identity on their linear span and scales an orthogonal null direction preserves every measured directional law (even all moments), but changes the simplex and its volume. Thus \(d\) is the sharp actual-direction count. Allowing only degree at most two in any \(d\) independent directions is insufficient as well: in the two-normal generalization, whiten the reference covariance by an invertible linear coordinate change. Choose each measured row's pullback to have its prescribed length, but change one of its pairwise inner products while preserving independence. The affine map preserves all mean/variance rows and changes covariance, giving a distinct simplex. No conclusion about alternative compressed row choices through higher degrees is made by this last lower.

## 3. Global-small-residual alternatives

For noisy moments \(1,2,3\), the first two locate and scale each row to \(O(\delta)\), and the cubic skew deficit is \(O(\delta)\). The preceding sphere estimate then gives vertex levels within \(O(\sqrt\delta)\) of their corresponding high/low reference levels. Group the \(d\) coordinate indices by which competitor vertex carries their near-high entry. This gives a set partition of \(\{1,\ldots,d\}\). The limiting block simplex has the base (all-low) vertex and one additional vertex for each block, raising exactly that block's coordinates to high. Every competitor is within \(O(\sqrt\delta)\) of its associated block simplex, by matching the \(d+1\) vertex lists allowing repetitions at the base. The singleton partition is \(P\); every coarser partition has lower dimension. A volume floor excludes the latter for sufficiently small residual.

Each block limit really is achievable by positive-volume competitors: perturb the repeated or linearly dependent limiting vertex list infinitesimally to an affine-independent one. In particular no area-free global-small-residual bound to \(P\) alone is possible. At \(P\), split two of the tied low levels in one ray at equal opposite velocities, retaining all other coordinate levels. The row changes only quadratically in \(t\), and the Hausdorff motion is order \(|t|\), so the local square-root rate is sharp. Opposite signs of the split exchange the two perturbed levels without changing the whole ray law, giving distinct nearby simplices with equal complete profiles. Choose the low-entry pair whose vertices differ in another coordinate so the exchange really changes the point set.

## 4. Optional compressed actual-ray rows

The same actual-ray choice can use \(d\) means and **one aggregate** quartic-minus-cubic-minus-quadratic expectation to identify \(P\) and retain the stated square-root alternatives. On each mean-centered row use the companion Pearson tangent test: writing \(u=\sum a_i^3\), one has \(h_4\ge(1/8+1/(4n))S^2+u^2/(4S)\), with equality for the two-level pattern. Subtract its tangent affine in \((S,u)\) at the reference maximum-skew level array. Its nonnegative slack controls scale and both-level regression residuals quadratically. Summing over the \(d\) rays and using the same exact assignment and noisy rounding gives the claim. This is compressed but not the optimal arbitrary mixed-polynomial two-summary theorem.
