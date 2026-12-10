# Why the final scalar is needed in the sparse two-batch design

Consider the calibrated sparse retrieval whose first direction gives raw moments through degree two (or probability-normalized moments through degree \(N\)), and whose second direction gives its **whole** profile or its equivalent exact finite batch. These two batches alone cannot guarantee both global identification and local Lipschitz stability. The extra scalar in the construction is therefore not vacuous. This is a lower bound for this particular two-batch design with its sharp first-degree cutoff, not for arbitrary alternative measurement menus.

Use coordinates so the second projected coordinate is \(x\), and the first is \(n=sx+ty\), \(t\ne0\).

## Raw first degree two: obstruction at every strict reference

For a given strict polygon \(P\), let \(X,Y\) have its uniform probability law. The chordwise shear
\[
Q_\beta=\{(x,y+\beta(x-\mathbb E[X])):(x,y)\in P\}
\]
has determinant one, the same area, exactly the same raw \(x\)-profile, and the same first directional mean. Its first-direction variance changes from that of \(P\) by
\[
2t\beta\,\operatorname{Cov}(X,n)+t^2\beta^2\operatorname{Var}(X).
\]
If \(\operatorname{Cov}(X,n)\ne0\), the nonzero root \(\beta_*=-2\operatorname{Cov}(X,n)/(t\operatorname{Var}(X))\) is a distinct strictly convex candidate with all the two-batch data equal. Distinctness follows from the cross covariance changing by \(\beta_*\operatorname{Var}(X)\), since \(P\) has positive area. If that covariance is zero, opposite small shears \(Q_\beta,Q_{-\beta}\) have exactly equal two-batch data, so no pairwise local injectivity; in addition their residuals from \(P\) are \(O(\beta^2)\) while their Hausdorff distance from \(P\) is \(\Omega(|\beta|)\) by a strictly exposing normal. Thus no reference-local Lipschitz estimate either. This covers every nonparallel calibrated second direction, including untied ones.

## Normalized first degree \(N\): obstruction at regular references

Take \(P\) a centered regular \(N\)-gon in orthonormal coordinates aligned with the second normal. All affine images
\[
Q_{\beta,\lambda}=\{(x,\lambda y+\beta x):(x,y)\in P\},\qquad
\lambda>0,\quad (s+t\beta)^2+(t\lambda)^2=s^2+t^2
\]
share its full normalized second-direction profile. The parameter ellipse half with \(\lambda>0\) corresponds to an open half-circle of first-direction linear forms pulled back to \(P\), of fixed norm. All first-direction moments of degrees below \(N\) are constant on it by the angular isotropy of a regular polygon. The degree-\(N\) moment has the form \(C_0+C_1\cos(N\theta-\phi)\) with \(C_1\ne0\) by the nonzero pure complex moment computation; \(\theta\) lies in an angle interval of length \(\pi\). If the target value is nonextremal, it is attained at least twice on this interval, since the phase interval has length \(N\pi>2\pi\). Distinct parameters give distinct shapes by covariance. If the target is extremal, the derivative in the nonzero affine tangent along the ellipse vanishes, while the target's Hausdorff motion is first order; again reference-local Lipschitz fails (and opposite small phases are pairwise indistinguishable). Thus one further scalar is needed in the worst case to obtain both guarantees in the normalized version as well.

These obstructions persist if the finite second batch is replaced by more information, namely the full second profile. The calibrated construction proves that one further degree-\(N\) shifted scalar does suffice, after observing the same two batches. Analytic proof, not Lean-compiled.
