# Proper branches: sharp full Hausdorff modulus at every vertex cap

Fix a proper partition block \(S_\pi\) with \(m<d\) blocks in the calibrated simplex problem. Let the positive-volume competitor have at most \(N\ge d+1\) vertices and normalized moment residual \(\delta\) through degree 3. Then the sharp full Hausdorff exponent is
\[
\boxed{\quad \frac1{\max(2,\min(d,N-d))}\quad}.
\]
There is no volume floor, no high-support measurement and no angular assumption. For \(N=d+1\) this is the known square-root simplex result. For all \(N\ge d+2\) the capped **high** vertex gives the matching lower. The main new point is that the low vertex cannot be worse: use an auxiliary exposing linear functional to localize the all-low test near just one extreme vertex of the whitened base, so the coordinate hitting set depends on its local multiplicity, not on the whole collapsed base cluster.

## 1. Exact form of the whitened limit

Argue by subsequences after whitening. The competitors have bounded diameter and identity covariance; their limit \(K\) is full-dimensional. Vertex lists and the calibrated affine height functions converge. The \(m\) representative projections are rank \(m\), since their widths tend to those of the standard \(m\)-simplex while the whitened bodies are bounded. Every limiting representative marginal is the reference cone. Hence, by exact equality in the cone law, \(K\) is a pyramid in each representative coordinate, one apex \(v_i\) at \(x_i=1\) and base face at \(x_i=0\); the apex projections are the respective standard coordinate points.

Let \(B_0=K\cap\{x_i=0\text{ for every representative }i\}\). Exact successive pyramid decompositions show
\[
K=\operatorname{conv}(B_0,v_1,\ldots,v_m).
\]
Indeed peel off the i-apex with coefficient equal to the i-coordinate; all other apex coordinates are zero, so previously cleared coordinates stay zero when the decomposition is continued. A point with representative sum less than one (e.g. the centroid) leaves positive weight at the common base after all stages. As \(K\) is full-dimensional, \(B_0\) has dimension precisely \(k=d-m\), the common-coordinate kernel dimension. It is an exposed face (all reps are nonnegative), hence every extreme base vertex is a genuine vertex of \(K\).

There are \(p\ge k+1\) such base vertices and \(m\) different apex vertices. Every extreme vertex of \(K\) is the limit of at least one index in the fixed competitor lists. Choose a base vertex \(b_0\) whose number \(r_0\) of limiting competitor vertex indices is least among the base vertices. Then
\[
1\le r_0\le\left\lfloor\frac{N-m}{p}\right\rfloor
\le\left\lfloor\frac{N-m}{d-m+1}\right\rfloor. \tag{1}
\]
These are distinct cluster counts in the whitened body, even though every base vertex has physical representative coordinates zero.

Choose an affine linear functional \(\ell\) in whitened coordinates exposing \(b_0\) uniquely in the finite polytope \(K\), normalized by \(\ell(b_0)=1\). There is \(c>0\) so \(\ell\le1-c\) at every other limiting vertex of the competitor lists (not merely the extreme ones distinct from \(b_0\)), since the list is finite and the exposed face is a singleton. The restriction of \(\ell\) to \(B_0\) is nonconstant because \(k\ge1\). Choose a fixed \(\beta<1\) close to one, in the interior of the range of \(\ell\) on \(B_0\), and a fixed open window \(J\) about \(\beta\) with \(\inf J>1-c/4\).

## 2. The low-window induction can retain an auxiliary exposing window

The real cap / bad-section induction of the unconditional low-vertex proof still works with the extra requirement \(\ell(q)\in J\), provided all its prescribed positive nonlow representative centers and all fixed intermediate comparison levels are sufficiently small. Here \(\ell\) is a *fixed affine linear functional on the whitened sequence*, not an additional measurement.

Justification of the added feasibility: if a fixed positive representative vector \(u\) has sufficiently small total weight \(S\), the corresponding exact limit fiber is
\[
(1-S)B_0+\sum_i u_i v_i .
\]
Thus its \(\ell\)-range contains \(\beta\) strictly inside, uniformly for all such sufficiently small \(S\). A point with \(\ell=\beta\) can be chosen in its relative interior; because every \(u_i>0\) and \(S<1\), this point is in the full ambient interior of \(K\). In the base stage of induction the distinguished coordinate is at a fixed small positive comparison level and all other representatives are in fixed small positive windows. A true full-dimensional neighborhood of the limiting point just described persists in the approximating convex bodies; the actual affine height maps converge, so a smaller transverse ball in the actual comparison section satisfies these windows and the narrow \(\ell\)-window. This gives the required genuine cap for the base stage.

For subsequent stages carry \(\ell\) as another nonlow window. The true source cap is sent forward to the target comparison plane by the earlier adaptive-bin perspective: choose a source low coordinate with maximal relevant actual-apex leak, select a bin of width proportional to \(h/(h+M)\), and the Jacobian recovers that bin loss. For the additional \(\ell\)-window no small-apex-leak condition is needed: \(\ell\) is bounded on these bodies and the forward weight can be made arbitrarily small using the same bin-width constant. Narrow source windows then land in the narrow cap window for \(\ell\). In the subsequent Brunn–Minkowski argument, the bad part of the low section can also fail the \(\ell\)-window; choosing the fixed comparison level small ensures that blending with the fixed high section changes \(\ell\) by less than a quarter window width. Thus the bad-part Minkowski sum still misses the cap. The size-root defect remains \(O(\delta/h^2)\), and the entire previous positive-volume induction is unchanged. All new fixed positive representative centers are chosen small enough to retain the feasibility property above (there are at most \(m\) of them); \(\ell\)'s center \(\beta\) and target window remain fixed.

In particular, if \(I\) is any nonempty set of representative indices and \(\delta=o(h^{|I|+1})\), \(\sqrt\delta=o(h)\), this augmented induction produces an actual point with all indices of \(I\) at \(O(h)\) prescribed low tolerances, all other representatives in arbitrarily small fixed positive windows, and \(\ell(q)\in J\). Stop the standard induction at \(k=|I|-1\), where the budget required is precisely \(\delta/h^2=o(h^k)\).

## 3. Local hitting set for the low vertex

Suppose the origin is missed by much more than \(\delta^{1/(\min(m,r_0)+1)}\) along the chosen sequence. As usual this gives \(h=\min_Q\sum_{\rm rep}x_i>0\), \(h\to0\), and \(\sqrt\delta=o(h)\), by the scalar floors and copy thickness. For every actual vertex whose index belongs to the cluster of \(b_0\), pick one representative coordinate of height at least \(h/m\), and let \(I\) be their union (pass to a fixed subset along a subsequence). Then \(1\le |I|\le\min(m,r_0)\). The selected sum \(H_I\) is at least \(h/(2m)\) at every vertex in that cluster, because the other selected coordinates are bounded below by \(-O(\sqrt\delta)\). Everywhere else on the vertex list, \(H_I\ge-O(\sqrt\delta)\).

Apply the augmented induction to \(I\), with low tolerance so small that the selected sum at the resulting point \(q\) is at most \(h/(8m)\). The perturbation assumptions give the required \(\delta=o(h^{|I|+1})\). By \(\ell(q)>1-c/4\), any convex representation of \(q\) has weight bounded below by (say) \(1/2\) on the \(b_0\)-cluster: on that cluster \(\ell=1+o(1)\), elsewhere \(\ell\le1-c+o(1)\). Consequently \(H_I(q)\ge h/(4m)-O(\sqrt\delta)\), contradiction. Thus along the subsequence the low-vertex exponent is \(1/(\min(m,r_0)+1)\). By (1) this yields the uniform bound with \(r_0\) replaced by \(\lfloor(N-m)/(d-m+1)\rfloor\); the choices of \(\ell\) and windows may depend on the subsequential limit, as is legitimate in a contradiction proof.

## 4. Compare the exponents and attain the winner

Put \(s=N-d\) and \(s_0=\min(d,s)\). The sharp high-support cap law and the actual high-apex alignment give high vertex error \(O(\delta^{1/s_0}+\sqrt\delta)\). The outward error is always \(O(\sqrt\delta)\). By (1), the denominator in the low-vertex rate is at most
\[
1+\min\left(m,\ 1+\left\lfloor\frac{s-1}{k+1}\right\rfloor\right).
\]
When \(s=1\) this is 2. When \(2\le s\le d\), it is at most \(2+\lfloor(s-1)/2\rfloor\le s\), since \(k\ge1\). When \(s\ge d\), it is at most \(m+1\le d\). Thus the low error is never worse than the two other errors, yielding the claimed full bound.

For \(s=1\), the exact-high affine simplex perturbation gives \(\Theta(\sqrt\delta)\) on each proper branch, including the single block by its transverse witness. For \(s\ge2\), the sharp capped high law's edge-cut witness with \(s_0\) cut edges has at most \(N\) vertices, misses the corresponding high vertex by \(\Theta(t)\), and has residual \(\Theta(t^{s_0})\). Its invertible copying perturbation places it on any prescribed proper branch with positive volume. This matches the full error upper.
