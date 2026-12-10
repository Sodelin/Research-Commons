# The full-reference intermediate vertex-cap modulus is sharp

In dimension \(d\ge2\), on the **full-dimensional reference branch** \(S=\operatorname{conv}(0,e_1,\ldots,e_d)\), a positive-volume competitor of at most \(N\ge d+1\) vertices and normalized calibrated moment residual \(\delta\) through degree 3 satisfies
\[
\boxed{\ d_H(Q,S)\asymp_{\rm sharp}\delta^{1/(\min(d,N-d)+1)}\ } .
\]
This is the uniform upper rate and a matching sequence at each cap, not a claim about every single competitor. No measured high-support data. It interpolates exactly between the simplex square-root class, the known one-extra cube-root class, and the unrestricted \(1/(d+1)\) rate. For the upper proof, an even finer low-corner exponent depends on the number of vertices that actually limit to the origin along the sequence.

The key distinction from the capped high-support law is that a missed low origin can be tested using only one **selected representative coordinate per near-origin vertex**. A fixed small total-sum region suppresses all the other vertices in any convex representation. Thus the unconditional low-window induction can stop at the size of this finite hitting set, not at the ambient dimension.

## Upper

Let \(s=\min(d,N-d)\). The prior outward bound is \(O(\sqrt\delta)\) and the sharp capped high-support law bounds the actual high support errors by \(O(\delta^{1/s})\). The individual high-vertex alignment error is \(O(\sqrt\delta+\max_i|\max_Q x_i-1|)\), so both errors are absorbed by \(\delta^{1/(s+1)}\). By convexity only the reference origin remains.

Suppose the origin is missed by much more than \(\delta^{1/(s+1)}\). In the full branch the physical calibrated polytopes tend to \(S\), so pass to a subsequence with a fixed number of vertices, convergent vertex lists, and
\[
h=\min_Q H>0,\quad H=\sum_{i=1}^d x_i,\qquad
h/\delta^{1/(s+1)}\longrightarrow\infty.
\]
The reduction from origin distance to \(h\) uses the uniform lower coordinate bound \(-O(\sqrt\delta)\) and \(s\ge1\). In particular \(\sqrt\delta=o(h)\). Let \(W\) be the vertex indices whose limits are the origin. Every reference \(e_i\) is extreme, so is the limit of at least one other vertex; similarly \(W\) is nonempty. Therefore \(r=|W|\le N-d\). Choose a fixed \(c>0\) so every vertex outside \(W\) has \(H\ge c\) along the subsequence, possible because its limit in \(S\) is nonzero.

For each vertex in \(W\), pick a coordinate whose value is at least \(h/d\), and let \(I\) be the union of these coordinate indices. It is nonempty, \(|I|\le\min(d,r)\le s\), and can be fixed by taking a subsequence. On every vertex in \(W\) the selected sum satisfies
\[
H_I:=\sum_{i\in I}x_i\ge h/d-O(\sqrt\delta)\ge h/(2d)
\]
for small residual: use the chosen coordinate and the uniform low floors for the other selected coordinates. At every other vertex \(H_I\ge-O(\sqrt\delta)\).

Apply the **unconditional actual-cap low-window induction** from the 20:30 origin proof to only the coordinates in \(I\). Specifically distinguish one \(i\in I\) at height \(\theta h\) and run through \(k=|I|-1\) additional low coordinates. Take \(\theta,\rho>0\) fixed so that the selected sum on the resulting good set is at most \(h/(8d)\). All remaining coordinates have fixed positive centers and windows so small that their total is less than \(c/4\). That induction needs only \(\sqrt\delta=o(h)\) and \(\delta/h^2=o(h^k)\) through its final stage; here \(\delta=o(h^{s+1})\) suffices. It requires no accurate high supports, because its adaptive source bin/central-perspective Jacobian cancellation removes that hypothesis. Thus it gives a real point \(q\in Q\) with those windows. Its total \(H(q)<c/2\), so any convex representation of \(q\) by the vertices has total outside-\(W\) weight at most \(1/2\): outside vertices all have \(H\ge c\), and all vertices have \(H\ge h>0\). Therefore
\[
H_I(q)\ge h/(4d)-O(\sqrt\delta),
\]
contrary to the good window requirement \(H_I(q)\le h/(8d)\). This proves the upper at the origin. The same argument along a specified limiting list gives exponent \(1/(\min(d,r)+1)\) there for the low vertex, irrespective of the separate high-cluster counts.

## Matching lower at each cap

Put \(s=\min(d,N-d)\). For \(s=1\), the earlier affine simplex perturbation with balanced low-vertex heights gives \(\delta\asymp t^2\) and distance \(\asymp t\) (even all highs exact).

For \(s\ge2\), choose \(s\) edges from the reference origin to distinct vertices \(e_i\), \(i\in I\). Cut through their points \(t e_i\) and through the other \(d-s\) original e-vertices. The cut removes the simplex with vertices \(0\), the \(s\) points \(t e_i\), and those \(d-s\) untouched vertices. Its volume fraction is \(t^s\), by scaling the selected edge vectors. The retained polytope has \(d+s\le N\) vertices and misses the origin by \(\asymp t\): its cut inequality is
\[
t^{-1}\sum_{i\in I} x_i+\sum_{i\notin I}x_i\ge1,
\]
so its total sum is at least \(t\). The reverse distance to the reference is \(O(t)\), since the maximal removed excess towards the origin lies at distance \(O(t)\) from the new face.

For an unselected coordinate the deleted simplex has the exact original cone marginal (one high 1 and \(d\) zeros), so that row's moments remain exact. For a selected coordinate the deleted marginal is the scalar reference cone scaled by \(t\). Put \(p(X)=X^3-6X^2/(d+3)+6X/((d+2)(d+3))\), the calibrated affine-stationary influence cubic of zero reference mean. The deleted integrand has conditional expectation \(c_d t+O(t^2)\), since \(p'(0)>0\) and the scaled cone mean is \(t/(d+1)\). The retained normalized projected law consequently has influence expectation \(-c_d t^{s+1}+O(t^{s+2}+t^{2s+1})\).

The raw first two moments of the retained laws differ by \(O(t^s)\); adjust each selected coordinate affinely to match its first two reference moments exactly. The affine adjustments move the body by \(O(t^s)=o(t)\). Their change to the influence expectation is only \(O(t^{2s})\), since its two affine first derivatives vanish for the reference and the uncorrected raw moment errors were \(O(t^s)\). As \(2s>s+1\), the corrected cubic residual is therefore \(\Theta(t^{s+1})\), while the first two moments match and the origin gap stays \(\Theta(t)\). The affinely corrected body has the same vertex count and positive volume. This matches the upper for every cap.
