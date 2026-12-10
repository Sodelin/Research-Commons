# Sparse calibrated retrieval: sharp first-batch degree and lower final degree

This refines [the calibrated retrieval proof](calibrated-sparse-two-batches-one-scalar.md). Under its hypotheses, the third calibrated scalar may have degree \(N\), not \(2N-3\). Also the first-batch cutoffs used there, degree 2 raw and degree \(N\) normalized, are sharp for **guaranteeing a finite exact alias list at every strict reference**, even if the second calibrated profile is measured completely. No optimality is asserted for the second-batch degree or the final scalar degree.

## Degree \(N\) suffices for the last scalar

All candidates in the finite list share an untied full profile and its \(N\) projected vertex levels, say for coordinate \(x\). Write \(c_Q(x)=(u_Q(x)+\ell_Q(x))/2\) for a candidate's chord centerline and \(w_Q(x)=u_Q(x)-\ell_Q(x)\) for its width. The centerlines are continuous piecewise affine on the same \(N-1\) cells. Their shared \(x\)-marginal density (using normalized coordinate variables in the raw case too, since area is then common) is positive on the common open support.

If all mixed moments of degrees at most \(N\) agree for two candidates, so do the \(N\) values \(\mathbb E[x^k y]\), \(0\le k<N\). Conditional mean given \(x\) is \(c_Q(x)\), so these are tests of the centerline difference by the powers \(x^k\) against their common positive marginal weight. The difference has at most \(N-1\) sign transitions by continuity and its \(N\) nodal values. A sign polynomial would detect any nonzero difference. Thus their centerlines agree.

Raw candidates have identical width and therefore coincide. For normalized candidates the common marginal fixes width up to a positive constant factor, and the conditional second moment is
\[
\mathbb E[y^2\mid x]=c_Q(x)^2+\frac{w_Q(x)^2}{12}
\]
by uniformity on each chord. With the same centerline, equality of \(\mathbb E[y^2]\) fixes the positive width factor. Thus normalized candidates also coincide. Any distinct candidate pair therefore differs in some mixed moment of degree at most \(N\). Expanding a shifted power \((x+t y+a)^N\) in \(t,a\) detects such a difference as a nonzero parameter polynomial. The same degree-\(N\) family separates each nonzero residual tangent by the universal edge-product tangent lemma. Avoiding finitely many parameter zero sets consequently gives the required one degree-\(N\) scalar.

## Sharp lower bound on first-batch degree for universal finiteness

Use coordinates \(x,y\) so the complete second profile is in \(x\), and the first nonparallel normal is \(s x+t y\), \(t\ne0\).

**Raw.** The area-preserving shear and chordwise translation \((x,y)\mapsto(x,y+\alpha+\beta x)\) leave the whole second profile unchanged. The first mean supplies only one scalar equation, solved by \(\alpha=-\beta\,\mathbb E_P[x]\). For any small nonzero \(\beta\) this gives a distinct strict polygon with the same first moments through degree 1 and the same full second profile. Distinctness follows, for example, since \(\operatorname{Cov}(x,y)\) changes by \(\beta\operatorname{Var}(x)\ne0\). Thus first degree at least 2 is necessary.

**Probability-normalized.** Let \(P\) be a centered regular \(N\)-gon with positive area, in orthonormal coordinates aligned with the second normal (uniform angular choice is immaterial). Affine images
\[
Q_{\beta,\lambda}=\{(x,\lambda y+\beta x):(x,y)\in P\},\qquad\lambda>0,
\]
share exactly its normalized \(x\)-profile. Retain parameters on the nontrivial ellipse arc
\[
(s+t\beta)^2+(t\lambda)^2=s^2+t^2,\qquad \lambda>0,
\]
which passes through \((0,1)\). Their first normalized moments through degree \(N-1\) equal \(P\)'s: under the affine map the first linear form becomes \((s+t\beta)x+t\lambda y\), of unchanged Euclidean norm, and the centered regular polygon's moments of degrees less than \(N\) are direction-independent for equal-length forms. This isotropy follows by expanding in \(z,\bar z\), since angular frequency \(p-q\ne0\) with \(p+q<N\) is killed by the \(2\pi/N\) rotation. The arc gives distinct shapes because their covariance matrices have cross term proportional to \(\beta\), and after \(\beta\) is fixed the \(y\)-variance fixes \(\lambda>0\). Thus no first-batch degree below \(N\) gives a universally finite list, even with the complete second normalized profile. This remains true for every choice of distinct first and second normals, including any untied calibrated second normal. The obstruction is specific to normalized data, since a raw second profile reveals area and fixes \(\lambda\).

Consequently the companion construction achieves the smallest first-batch degree for universal finiteness in both regimes, while its final moment can be shortened to the fixed degree \(N\). No claim is made that one cannot use different designs or add a scalar directly to a positive-dimensional alias set. Analytic proof, not Lean-compiled.
