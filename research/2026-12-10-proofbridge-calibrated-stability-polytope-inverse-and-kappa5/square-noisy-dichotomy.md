# Square sparse-ray stability: sharp cap-four rate and complete area-free alternative

Keep the two side normals of the oriented square \(P=[-1,1]^2\) and normalized moment orders \(1,2,4\) in both directions. Let \(\delta\) be their residual. The following sharpen the companion \(O(\delta^{1/3})\) positive-area theorem.

1. In the at-most-four vertex class the local pointwise rate is \(O(\sqrt\delta)\) and sharp. It is also a global-small-residual estimate to \(P\) at any fixed positive area floor.
2. Without an area floor there is a **global alternative**, for arbitrary convex competitors: either \(d_H(Q,P)=O(\delta^{1/3})\), or \(d_H(Q,L_\pm)=O(\sqrt\delta)\), where \(L_\pm\) are the two diagonal line segments of the square. Both rates in this alternative are sharp in their branches, already on sequences of pentagons and parallelograms respectively.

The segments are limits, not false exact positive-area matches. Near \(P\) the pointwise rate does not imply a pairwise inverse, even for complete profiles.

## 1. Sharp faster cap-four estimate

The companion moment identity gives for each axis, in interval units \([-1,1]\), a tent mode \(Z\) with \(|\mathbb EZ|=O(\sqrt\delta)\), \(1-\mathbb EZ^2=O(\sqrt\delta)\), \(\mathbb E(1-Z^2)^2=O(\delta)\); the actual bounding-box endpoints are \(O(\sqrt\delta)\) from the reference ones. Normalize to the exact box. For a Hausdorff-near four-vertex competitor, there is one vertex near each square corner, and in either projection the two near-left levels are \(-1,-1+d_-\) and the two near-right levels are \(1-d_+,1\). If \(d_->0\), the unique left supporting vertex gives endpoint density zero, so the tent mode measure has no atom at \(-1\) (each other mode contributes zero to that endpoint). There is only one remaining near-left mode, the positive interior slope break at \(-1+d_-\). This mode must carry mass bounded below: the mode's mean tends to zero and second moment to one, so its left-side total mass tends to \(1/2\). Then
\[
\mathbb E(1-Z^2)^2\ \ge c[1-(-1+d_-)^2]^2\ \ge c' d_-^2.
\]
The same argument at the other endpoint gives \(d_\pm=O(\sqrt\delta)\), with tied endpoints trivial. Apply in both axes and match corners. Exact uniqueness plus compactness at any area floor supplies the Hausdorff-near hypothesis.

For sharpness use independent uniform \(U,V\in[-1,1]\) and the parallelogram with probability coordinates
\[
X=(U+tV)/\sqrt{1+t^2},\qquad Y=V .
\]
Means and variances agree, and the only fourth discrepancy is \(4t^2/[15(1+t^2)^2]\). The \(x\)-support discrepancy is of order \(|t|\). The opposite shears \(t,-t\) have identical complete axis profiles and are distinct for nonzero \(t\).

## 2. Compactness reduces the area-free question to a diagonal

Uniformly bounded first/second rows bound the support. The actual axis interval endpoints remain \(O(\sqrt\delta)\) close to \(\pm1\) by the companion argument, with no area lower bound. Every Hausdorff subsequential limit of data-converging competitors is therefore either the positive-area square by exact uniqueness and measure continuity, or a segment with both coordinate spans \([-1,1]\), hence one of the two diagonals. The square branch is covered locally by the companion cubic-root proof. It remains to bound any sequence converging to a diagonal.

Apply the near-identity coordinate interval changes to make each competitor's bounding box exactly \([-1,1]^2\), and reflect \(y\) if necessary so the limiting diagonal is \(y=x\). The normalized marginal means, second moments, and second-moment differences are within \(O(\sqrt\delta)\) of the square values; the standardized fourth deficits are still \(O(\delta)\). Let
\[
h=\max_Q |y-x|.
\]
Hausdorff distance to the diagonal is comparable to \(h\): one side follows from perpendicular distance, the other from existence of a point in the convex body at every horizontal coordinate in \([-1,1]\).

Suppose for contradiction along a sequence \(h/\sqrt\delta\to\infty\). Work in bounded stretched coordinates \(u=(x+y)/2,\ v=(y-x)/h\). Their bodies converge along a subsequence to a compact convex set \(K\), and their uniform probability measures have a weak subsequential limit supported there. From the normalized marginal moment estimates, \(\mathbb E v=O(\sqrt\delta/h)=o(1)\), \(\mathbb E(uv)=O(\sqrt\delta/h)=o(1)\), and \(\operatorname{Var}(u)\to1/3\). If \(A/h\to0\) along a further subsequence, \(K\) has area zero (the affine stretching scales area by \(1/h\)), so must lie in a line \(v=c u+b\) since its \(u\)-variance is nonzero. Its limiting measure identities force \(c=b=0\), contradicting \(\max_K|v|=1\) by Hausdorff convergence. Hence, passing to a subsequence, \(A/(2h)\to d_0>0\), with an upper bound because \(|y-x|\le h\).

## 3. Tangent squeeze on the thin diagonal branch

Use the same four central endpoint tangents and the same curvature estimates as in the cubic-root proof, but keep the area factor: the weighted curvature of each endpoint graph is \(O(A\delta)\), not just \(O(\delta)\). For any fixed \(C>0\), on \(|x|,|y|\le1-Ch\) every tangent/graph error is therefore \(O(A\delta/h^2)=o(h)\), and the marginal densities are \(1/2+O(\sqrt\delta+\delta/h^2)=1/2+o(1)\). These are exactly the earlier tent and Green-kernel estimates with the distance to the endpoints taken as \(Ch\).

Denote the affine tangents for upper/lower vertical-slice ends by \(x+h u_h(x),x+h l_h(x)\), and that for the right horizontal-slice end by \(y+h r_h(y)\). The correction functions are affine and uniformly bounded: on a fixed interior interval the actual endpoints are within \(h\) of the diagonal, and their tangent errors are \(o(h)\). Take subsequential affine limits \(u_*,l_*,r_*\). The width estimate gives \(u_*-l_*=d_0\), a positive constant.

For fixed interior \(y\), the rightmost point at level \(y\) has \(x=y-h\,l_*(y)+o(h)\). Indeed the lower graph there is \(L(x)=x+h l_h(x)+o(h)\) uniformly on a fixed interior interval. It is strictly increasing there for small \(h\): for a convex graph within \(h\) of \(x\), the slopes on a compact interior interval are \(1+O(h)\) by outer secants. The intersection \(L(x)=y\) exists near \(y\) and is the rightmost admissible point; the upper endpoint lies strictly above at these interior chords by their width. All competitors at this \(y\) have \(|x-y|\le h\), so no other interval matters. This proves \(r_*=-l_*\) as affine functions.

Evaluate the upper graph at \(x=1-Ch\); the square box forces
\[
1-Ch+h u_h(1-Ch)+o(h)\le1,\quad\text{hence }u_*(1)\le C .
\]
The right graph at \(y=1-Ch\) similarly gives \(r_*(1)\le C\). Since these hold for every fixed positive \(C\), they imply \(u_*(1)\le0\) and \(l_*(1)=-r_*(1)\ge0\), contradicting \(u_*-l_*=d_0>0\). Thus \(h=O(\sqrt\delta)\) on the diagonal branch. Undoing the bounding-box normalization preserves that rate. The sequence contradiction proves uniform constants for the global alternative.

Diagonal sharpness comes from the centered thin parallelogram \(X=(U+tV)/\sqrt{1+t^2},\,Y=(U-tV)/\sqrt{1+t^2}\) with \(U,V\) independent uniform on \([-1,1]\): both variances are exact, both fourth residuals are order \(t^2\), and its diagonal Hausdorff error is order \(|t|\). The square-branch sharpness is the corner-cut pentagon in the companion result.

See the [basic square cube-root argument](square-cuberoot.md) and the [calibrated exact-data distinction](https://github.com/Sodelin/Research-Commons/blob/959b0be914fa87fb9aa07f9e52e23cc95c63cc48/research/2026-12-10-proofbridge-sharp-summaries-gap-stabilization-and-6555-closure/two-ray-calibrated-triangle-square.md).