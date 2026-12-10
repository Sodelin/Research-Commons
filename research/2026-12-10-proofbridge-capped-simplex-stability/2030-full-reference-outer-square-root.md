# Full-reference outward error is also unconditionally sharp at square-root scale

For the full-dimensional calibrated reference branch \(S=\operatorname{conv}(0,e_1,\ldots,e_d)\), arbitrary convex competitors with normalized first-three-moment residual \(\delta\) satisfy
\[
\sup_{q\in Q}\operatorname{dist}(q,S)=O(\sqrt\delta)
\]
without high-support data. The exact-high affine perturbation from the earlier outer-sharpness note is a matching lower example. The reverse directed error can still be of order \(\delta^{1/(d+1)}\) from the low-face cut. This closes the full-dimensional exception left open by the earlier proper-outer note.

Reuse the fixed-interior virtual-cone \(L^1\) comparisons and virtual-apex coordinate lemma of the unconditional proper-outer proof. Both apply unchanged when \(m=d\): the leakage test for any distinct i,j uses only the two fixed interior bands, one low j-slab, and convergence of the joint representative projection to a standard simplex, not a positive-dimensional kernel of all \(d\) coordinates. Thus the virtual high apices \(v_i\) have \(x(v_i)=e_i+O(\sqrt\delta)\), and in any prescribed compact i-band strictly within \((0,1)\), \(Q\triangle C_i\) has volume \(O(\sqrt\delta)\) (choose the fixed comparison sections above the band). Work throughout in the bounded whitened coordinates of those notes.

## Omit one coordinate to expose an interval fiber

Fix a coordinate \(i\), and use just the other \(d-1\) coordinates as representative projection for this chart. Write \(J=\{1,\ldots,d\}\setminus\{i\}\). As in the proper-outer proof, use \(v_j\), \(j\in J\), as virtual chart apices. In affine coordinates put
\[
q=o+z e+B w,\qquad H_J'=\sum_{j\in J}w_j .
\]
Here \(o\) has all calibrated coordinates zero, \(B\) has columns \(v_j-o\), and \(e\) spans the kernel of the \(J\)-projection, normalized by its i-coordinate gradient being one. These changes have uniformly bounded linear parts and inverses: the full calibrated projection converges to a full-dimensional simplex while whitened supports are bounded, hence the full projection gradients have a uniform least singular value. In particular \(x_i(q)=z+O(\sqrt\delta)\) on bounded sets, and \(H_J'\) differs from \(\sum_{j\in J}x_j\) by \(O(\sqrt\delta)\). For \(H_J'<1\) use projective coordinates \(u=w/(1-H_J')\), \(y=z/(1-H_J')\); the inverse is
\[
\Phi(u,y)=o+\frac{y e+B u}{1+\sum u_j}.
\]
Write \(Y(u)=\{y:\Phi(u,y)\in Q\}\), a compact interval. On any fixed positive rectangle for \(u\), all these intervals have lengths bounded above and away from zero, by full-dimensional compactness with representative projections in a fixed interior subregion.

Virtual apex translation in any coordinate \(u_j\) preserves membership in the corresponding virtual cone. The same Fubini, change-of-variables and telescoping argument in the proper-outer proof gives
\[
\int_U\int_U |Y(u)\triangle Y(u')|\,du\,du'=O(\sqrt\delta)
\]
on any fixed positive rectangle \(U\). Upper endpoint differences are bounded by a constant times interval symmetric difference: for overlapping intervals this is immediate, and for disjoint intervals use the uniform positive length and bounded endpoints. The upper endpoint is a concave function of \(u\), since the positive-denominator projective image of \(Q\cap\{H_J'<1\}\) is convex. Thus the same Jensen midpoint argument upgrades averaged endpoint constancy to
\[
\sup Y(u)=c+O(\sqrt\delta)
\]
on any fixed smaller rectangle, for some constant \(c\) depending on the body. Qualitative convergence to \(S\) gives \(c\to1\) and inferior endpoints tending to zero on these compact interior rectangles.

## The omitted virtual cone calibrates the upper interval endpoint

In the above chart the omitted virtual apex satisfies \(r_v=1-H_J'(v_i)=1+O(\sqrt\delta)\) and \(z_v=1+O(\sqrt\delta)\), by virtual-apex coordinate accuracy. Claim \(c=1+O(\sqrt\delta)\). Otherwise along a contradiction sequence let \(h=|c-1|\gg\sqrt\delta\), with \(h\to0\). Take \(u\) in a fixed small positive bundle about \(u=(1,\ldots,1)\) and \(y\) in the interval \([c-\eta h,c-\eta h/2]\) for a sufficiently small fixed \(\eta>0\). By the endpoint control and lower endpoint qualitative limit, the corresponding region is in \(Q\); it has ambient volume \(\gtrsim h\), and i-heights in a fixed interior band about \(1/d\). Discard points outside \(C_i\) at \(O(\sqrt\delta)=o(h)\) volume cost.

Send the remainder by a fixed small homothety of ratio \(\alpha\) about \(v_i\): choose \(\alpha>1\) if \(c>1\), and \(\alpha<1\) if \(c<1\). The outputs remain in \(C_i\), in a fixed i-interior band, and have \(u'\) in a fixed positive rectangle (use a small enough \(|\alpha-1|\)). Writing \(r=1-H_J'\) at the source and \(r'=\alpha r+(1-\alpha)r_v\) at the target, their fiber coordinate satisfies
\[
r'(y'-c)=\alpha r(y-c)+(\alpha-1)(c r_v-z_v).
\]
The second term is bounded below by \(c_1h\) for the chosen sign, whereas the first is at least \(-C\eta h\). Thus \(y'>c+c_2h\), outside \(Q\) by the interval endpoint comparison. The image volume \(\gtrsim h\) inside \(C_i\setminus Q\) contradicts the fixed interior \(O(\sqrt\delta)\) discrepancy. This proves the endpoint calibration.

## Extrapolate the calibrated endpoint to arbitrary points of \(Q\)

Fix an interior \(u_0\) and take \(q_0=\Phi(u_0,y_0)\) at its actual upper fiber endpoint \(y_0=1+O(\sqrt\delta)\). For arbitrary \(p\in Q\), mix \(q_0\) with \(p\) at a fixed sufficiently small weight \(\lambda>0\). By qualitative convergence to \(S\), the mixed point has \(1-H_J'\) bounded below and its \(u'\) remains in a fixed positive rectangle where the endpoint comparison holds. Writing \(r_0=1-H_J'(q_0)\) and \(r_p=1-H_J'(p)\), its fiber coordinate obeys
\[
y'=\frac{(1-\lambda)r_0 y_0+\lambda z(p)}
         {(1-\lambda)r_0+\lambda r_p}.
\]
Since it belongs to \(Q\), \(y'\le1+O(\sqrt\delta)\). Inserting \(y_0=1+O(\sqrt\delta)\) yields \(z(p)\le r_p+O(\sqrt\delta)\). The bounded affine coordinate change now gives \(\sum_{j=1}^d x_j(p)\le1+O(\sqrt\delta)\). Every coordinate is also at least \(-O(\sqrt\delta)\) by the scalar low support bound. These are the defining inequalities for the reference simplex, proving the claimed outward distance. All fixed rectangles and comparison bands can be chosen with fixed margins before small residual, so the constants are uniform.
