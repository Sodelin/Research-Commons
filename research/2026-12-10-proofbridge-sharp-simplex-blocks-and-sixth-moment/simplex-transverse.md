# Degenerate blocks: sharp square-root thickness, and an in-plane 1/d obstruction

For the calibrated simplex rays with moments \(1,2,3\), consider competitors approaching a fixed partition block simplex. **Coordinates belonging to the same block differ by at most \(O(\sqrt\delta)\) uniformly on the competitor.** Thus the transverse thickness of any degenerate branch has a better rate than the general cap-free block Hausdorff modulus. This transverse rate is sharp.

However for **every proper block simplex**, its full Hausdorff branch cannot have exponent larger than \(1/d\): an in-plane high-apex clip realizes residual \(O(t^d)\) at distance order \(t\). This is sharp in the planar diagonal branch by the separate tent proof; in higher dimension a matching full branch \(1/d\) upper is not asserted.

## 1. A universal spherical Hessian at the cone skew maximum

The standardized scalar skewness of a directional marginal of a convex \(d\)-body is never greater than the calibrated cone value \(\kappa_d>0\). For completeness, exact equality to that value after location/scale means the first three moments match the affine cone, so our sign-separator theorem forces the cone law. To prove maximality, if a root-concave density on a given affine support had a larger skewness, continuously blend its \((d-1)\)-st root with a positive constant on the same support and renormalize the power. This has continuous standardized skew ending at zero. An intervening law would reach \(\kappa_d\) with both endpoint densities positive (the constant root has positive weight), impossible for an affine cone. Thus equality occurs only for a pyramid in that ray.

Now put the full-dimensional body in isotropic coordinates (\(\mathbb EY=0,\ \operatorname{Cov}Y=I\)). Its skew function on the unit sphere is the cubic \(s(u)=\mathbb E(u\cdot Y)^3\). At a maximal direction \(u\) the body is an actual pyramid by the exact cone argument. For a transverse unit vector \(v\perp u\), write \(X=u\cdot Y\), \(V=v\cdot Y\). The pyramid height parameter \(R\) has law \(\operatorname{Beta}(1,d)\), and \(X=(R-\mathbb ER)/\sigma_R\). The conditional transverse centroid interpolates affinely between the base centroid and apex transverse coordinate. Since \(\operatorname{Cov}(X,V)=0\), those two transverse coordinates coincide; since \(\mathbb EV=0\), both vanish. Hence \(V=(1-R)W\) for centered independent base variable \(W\), with \(\mathbb EV^2=1\), and
\[
\mathbb E X V^2
=\frac{1}{\sigma_R}\left(\frac1{d+3}-\frac1{d+1}\right)<0 ,
\]
because weighting by \((1-R)^2\) shifts the mean height to \(1/(d+3)\). Thus on every great-circle tangent \(v\),
\[
\frac{d^2}{dt^2}s(\cos t\,u+\sin t\,v)\bigr|_{t=0}
=-3\kappa_d+6\mathbb E X V^2
\]
is strictly negative by a dimension-only amount, uniformly across all such isotropic pyramids.

## 2. Two coalescing nearly maximal directions

Work in the calibrated coordinates of the global block theorem, with coordinate means \(\mu_i\), common reference variance \(V_*>0\), and competitor covariance \(\Sigma\). Whiten the current competitor using \(Y=\Sigma^{-1/2}(Z-\mathbb EZ)\). Its measured normalized directions become \(u_i=\Sigma^{1/2}e_i/\sigma_i\), \(\sigma_i^2=\operatorname{Var}Z_i=V_*+O(\delta)\). Their skew values are \(\kappa_d+O(\delta)\) and never larger than \(\kappa_d\).

If \(i,j\) belong to the same limiting block, \(\sup_Q|Z_i-Z_j|\to0\) by the block convergence, so \(\|u_i-u_j\|\to0\). The isotropic bodies are uniformly bounded by the marginal width estimate, and Hausdorff subsequential limits have positive volume: fixed identity covariance is impossible on a lower-dimensional support even for a weak probability limit. Their cubic tensors converge along such a subsequence. The common limit direction \(u\) is a cone-maximal direction on an isotropic limit body. The strictly negative spherical Hessian proved above persists uniformly on a small fixed neighborhood along the sequence, by continuity of cubic tensors and their spherical derivatives. Thus along the short geodesic joining \(u_i,u_j\), midpoint skew is at least their average plus \(c\,\operatorname{angle}(u_i,u_j)^2\). The global bound \(\kappa_d\) then gives \(\|u_i-u_j\|=O(\sqrt\delta)\). This compactness contradiction yields a uniform local estimate near the fixed block branch.

Since the whitened supports are bounded,
\[
Z_i-Z_j=(\mu_i-\mu_j)+(\sigma_i u_i-\sigma_j u_j)\cdot Y
\]
is uniformly \(O(\sqrt\delta)\) as claimed. To attain this transverse order choose the original simplex vertex list, let several coordinate highs in the desired block fall on one common vertex in the limit, and perturb its row arrays generically at order \(t\), splitting tied low coordinates with zero sum, while keeping the high unchanged. The split arrays may be chosen affine independent for all small nonzero \(t\): at the degenerate list high entries are fixed, and one may independently perturb the \(d\) low coordinates in each row by arbitrary zero-sum amounts, filling the missing rank (equivalently select a basis of the missing directions in the common base-vertex subspace for each repeated block). Orders \(1,2,3\) change by \(O(t^2)\) because the low reference values are tied and first-order sums vanish. A nonzero difference of low perturbations within a repeated block gives transverse support of order \(t\).

## 3. The distinct in-plane obstruction

In the original coordinate simplex \(S=\operatorname{conv}(0,e_1,\ldots,e_d)\), choose one representative from each desired block and let \(B\) be the idempotent linear map copying that representative coordinate into every row of its block. Then \(BS\) is exactly the target block simplex; \(B+\varepsilon I\) is invertible for every \(\varepsilon>0\). Before applying this map, clip a single high vertex \(e_r\) where \(r\) is a block representative, by imposing \(x_r\le1-t\). Its removed cap is a homothetic simplex of volume fraction \(t^d\). Put
\[
Q_t=(B+t^{d+1}I)\bigl(S\cap\{x_r\le1-t\}\bigr).
\]
This is a full-volume convex competitor. When \(\varepsilon=0\) and there is no clip, every measured coordinate law is the exact reference cone, because it copies a single simplex barycentric coordinate (including repeated copies). Removing a \(t^d\) fraction on bounded support changes all normalized moments by \(O(t^d)\), and the small invertible perturbation costs only \(O(t^{d+1})\). In the clipped block, a coordinate support is at most \(1-t+O(t^{d+1})\), so \(d_H(Q_t,BS)\ge c t\). Conversely the bodies approach \(BS\) within \(O(t)\), and all other block simplices remain a fixed distance away. This proves the in-plane exponent obstruction \(1/d\).

No claim is made that the transverse square-root rate controls in-plane shape, or that the global cap-free \(1/(d+1)\) upper is sharp at these collapsed branches.
