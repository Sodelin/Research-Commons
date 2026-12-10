# Sharp Hausdorff exponents on every calibrated simplex block branch

Let \(S=\operatorname{conv}(0,e_1,\ldots,e_d)\), \(d\ge2\), in the affine coordinates supplied by the \(d\) calibrated facet-to-apex scalar measurements, with normalized directional moments of degrees 1, 2 and 3. Write \(\delta\) for the maximum moment residual of a full-dimensional convex competitor \(Q\). A partition of \(\{1,\ldots,d\}\) into \(m\) blocks defines \(S_\pi=\operatorname{conv}(0,\mathbf1_{B_1},\ldots,\mathbf1_{B_m})\). For sufficiently small \(\delta\), the earlier cap-free block theorem locates \(Q\) near a unique \(S_\pi\). On that branch the **sharp** rate is
\[
d_H(Q,S_\pi)\ \le\ C_d\begin{cases}
\delta^{1/d},&m<d,\\
\delta^{1/(d+1)},&m=d.
\end{cases}
\]
No vertex cap or positive volume floor is imposed. Constants absorb the fixed affine coordinate change from an arbitrary reference simplex. The new statement is the upper bound for the intermediate branches \(2\le m<d\); the same argument gives the bound at the single-block endpoint as well.

We use the companion [mass-matched one-ray tangent fit](simplex-tangent.md) and [fixed-section virtual-cone scaffold](simplex-scaffold.md). The scaffold gives the outer inclusion and all high vertices within \(O(e)\), where \(e=\delta^{1/d}\), on every branch. Coordinates in the same block differ by \(O(\sqrt\delta)\) throughout \(Q\), and each coordinate has low support at least \(-O(\sqrt\delta)\). It remains to recover the all-low vertex. The new ingredients are an exactly containing sectional **erosion** with only \(O(\delta/r^2)\) excess volume and a central perspective whose sectional Jacobian is of order \(r\).

## 1. Whitened coordinates and the exact low-slice container

Work after whitening each competitor, so its uniform measure has zero mean and covariance identity. Continue to denote by \(x_i\) the affine functions giving the original calibrated heights. Their gradient norms are the original standard deviations and are bounded above and away from zero. The whitened bodies have uniformly bounded diameter and subsequential Hausdorff limits are full-dimensional, as in the scaffold. Use one representative per partition block; their joint projection converges to the standard \(m\)-simplex. This follows from the cap-free localization and uses only the original representative heights, not a comparison of whitened copies.

Write \(K_{i,t}=Q\cap\{x_i=t\}\). Choose the same fixed levels \(a=1/(16d)\), \(b=2/3\) in each height, and let \(\epsilon=\delta^{1/(d-1)}\). The virtual i-cone \(C_i\) from the scaffold has virtual apex \(v_i\) at \(B_i=1+O(\delta)\) and base level \(A_i=O(\delta)\). Its homothetic sections \((C_i)_t\) agree at levels \(a,b\) with \(K_{i,t}\) within \(O(\epsilon)\), and the fixed-section argument gives
\[
K_{i,t}\subseteq (C_i)_t + O(\epsilon)\mathbb B_i
\]
for every supported level \(t\) in any fixed middle band, where \(\mathbb B_i\) is the transverse unit ball in \(\ker \nabla x_i\). The virtual sections near 0 have a uniform transverse inball and bounded diameter; both properties follow by homothety from level \(a\), using full-dimensionality of every whitened limit and interiority of level \(a\). Distinct representatives satisfy \(x_j(v_i)=O(e)\) by the high-vertex alignment in the scaffold.

For \(A_i<r<a\), set \(\lambda=(a-r)/(b-r)\), and define the exact containing set
\[
V_{i,r}=\{q:x_i(q)=r,\ (1-\lambda)q+\lambda K_{i,b}\subset K_{i,a}\}.
\]
Here and below compact-set inclusion need not be strict. Convexity gives \(K_{i,r}\subset V_{i,r}\) and \((1-\lambda)V_{i,r}+\lambda K_{i,b}\subset K_{i,a}\). Brunn–Minkowski in the transverse \((d-1)\)-space therefore gives
\[
|V_{i,r}|^{1/(d-1)}
\le \frac{|K_{i,a}|^{1/(d-1)}-\lambda |K_{i,b}|^{1/(d-1)}}{1-\lambda}.
\]
Coarea gives \(|K_{i,t}|=|Q|\,\|\nabla x_i\| f_i(t)\), where \(f_i\) is the normalized measured scalar density. The tangent fit bounds the relative deficits to its fitted \(g_i(t)\propto(B_i-t)^{d-1}\) by \(O(\delta)\) at fixed \(a,b\), and \(O(\delta/r^2)\) at \(r\gg \delta\) near 0. The affine extrapolation in the display is therefore at most the fitted cone size root at \(r\), plus \(O(\delta)\). It follows, uniformly at \(r=\theta h\) with fixed \(\theta>0\), \(h\to0\), \(\delta/h^2\to0\) and \(h\gg\delta\), that
\[
0\le |V_{i,r}\setminus K_{i,r}|\le C_\theta\,\delta/h^2. \tag{1}
\]
These are absolute sectional volumes in the whitened Euclidean metric. Their scale constants are bounded: all bodies and fitted intervals are bounded, and the gradients are bounded. Every such \(r\) lies in actual support for the sequence used below.

Furthermore there is a homothety about a uniformly bounded point of \((C_i)_r\), with factor \(1-O(\epsilon)\), which maps the \(L\epsilon\)-parallel neighborhood of \((C_i)_r\) into \(V_{i,r}\) for any fixed \(L\). To verify it, use transverse support functions. The homothetic model satisfies
\[
(C_i)_a=(1-\lambda)(C_i)_r+\lambda(C_i)_b.
\]
The two fixed-section support errors \(O(\epsilon)\) mean that every point whose transverse support inequalities lie at least \(C\epsilon\) inside \((C_i)_r\) belongs to \(V_{i,r}\). Contracting even the \(L\epsilon\)-parallel set by \(1-C'\epsilon\) around the center of the uniform inball makes all these inequalities hold. The displacement is \(O(\epsilon)\) on bounded sets. This device does **not** bound the excess volume by a Hausdorff parallel-shell estimate; (1) was obtained separately from exact containment and Brunn–Minkowski. That distinction is needed when more than one other coordinate is low.

## 2. Induction producing simultaneous low coordinates

Argue by contradiction along a sequence in a fixed proper block branch \(m<d\). Put \(H=\sum_{i\text{ representative}}x_i\). If \(H\) is at most \(O(e)\) somewhere, the lower support bounds \(x_i\ge-O(\sqrt\delta)\) and block-copy bounds give a point within \(O(e)\) of the origin. Thus failure of origin recovery gives a subsequence with
\[
h:=\min_Q H>0,\qquad h\to0,\qquad h/e\to\infty.
\]
In particular \(\epsilon=o(h)\), and
\[
\delta/h^{k+2}\to0\quad \text{for every }0\le k\le m-1, \tag{2}
\]
since \(k+2\le m+1\le d\).

We claim the following uniform-in-the-sequence positive-volume statement (constants may depend on the fixed windows): choose a distinguished representative \(i\), a set \(L\) of \(k\) other representatives, fixed \(\theta,\rho>0\), and open windows about any vector of strictly positive values \(w_\ell\) on the remaining representatives, with \(\sum w_\ell<1\). Then the subset of \(K_{i,\theta h}\) with \(|x_j|\le \rho h\) for \(j\in L\), and with all remaining coordinates in those windows, has \((d-1)\)-volume at least \(c h^k\) for all sufficiently large members of the sequence. Empty remaining lists are allowed.

**Base \(k=0\).** The joint representative projection of \(Q\) converges to the standard \(m\)-simplex. A compact subset of its interior is eventually contained in the projections (by support functions and convexity; the below point has a fixed interior ball). Thus at level \(x_i=a\) a point of \(Q\) has other coordinates \((1-a)w_\ell\). Find a point of \((C_i)_a\) within \(O(\epsilon)\) and project radially from \(v_i\) to level \(\theta h\). The other coordinates of its image approach \(w_\ell\), since \(x_\ell(v_i)=O(e)\). The target model section has bounded diameter and uniform inball, so it has a fixed positive sectional volume inside the windows: mix this point with a uniformly small fixed fraction of the inball, leaving a strict margin. Contract this subset into \(V_{i,\theta h}\) as in §1. It stays in the windows and its volume remains bounded below. Subtract (1), which is \(o(1)\). This proves the base case, including when no windows are specified.

**Step \(k\ge1\).** Pick \(j\in L\). Source points lie in the actual section \(K_{j,\theta' h}\) with \(\theta'>0\) small and fixed. Apply the induction hypothesis there with low set \(L\setminus\{j\}\) and smaller low tolerance \(\rho' h\), with \(\rho'>0\) fixed. Use fixed source windows near \(x_i=a\) and \(x_\ell=(1-a)w_\ell\) for all the remaining indices \(\ell\). This list has positive entries and sum \(a+(1-a)\sum w_\ell<1\), so the induction applies. It yields a measurable source set \(E\) of volume at least \(c h^{k-1}\).

Project \(E\) centrally from \(v_i\) to \(x_i=r=\theta h\), using
\[
y\longmapsto v_i+\Lambda(y)(y-v_i),\qquad
\Lambda(y)=\frac{B_i-r}{B_i-x_i(y)} .
\]
The factor is bounded above and away from zero, since \(x_i(y)\) is in a fixed small window about \(a\); it tends uniformly to \(1/(1-a)\) as that window shrinks and \(h\to0\). The remaining nonlow coordinates land strictly inside their prescribed windows by continuity and sufficiently small fixed source windows. Since \(x_\ell(v_i)=O(e)=o(h)\) for every other representative, the former distinguished \(j\) coordinate and every other low coordinate land in \(|x_\ell|\le \rho h/2\) by choosing \(\theta',\rho'\) sufficiently small. The fixed middle-band inclusion implies that the image lies in an \(O(\epsilon)\)-parallel neighborhood of \((C_i)_r\): for each source point there is a model point at the *same* \(i\)-height within \(O(\epsilon)\), and both use the same factor \(\Lambda\).

The perspective is injective because its apex is off the source plane: \(\theta' h-x_j(v_i)\) is comparable to \(h\) in absolute value. The absolute sectional Jacobian is
\[
J(y)=\Lambda(y)^d
   \frac{\operatorname{dist}(v_i,\{x_j=\theta'h\})}
        {\operatorname{dist}(v_i,\{x_i=r\})}
\asymp h .
\]
For a direct derivation, include the ray vector as the first column of the determinant for source or target surface coordinates. Derivatives of \(\Lambda\) add only multiples of that ray, so the determinant scales by \(\Lambda^d\). On either hyperplane its absolute value is the surface-area Jacobian times the apex-to-plane distance. The source distance is comparable to \(h\) and the target distance to 1 because the height gradients are uniformly nondegenerate. Hence the image has sectional volume at least \(c' h^k\).

Use the contraction of §1 to place this image inside \(V_{i,r}\). Its displacement \(O(\epsilon)=o(h)\) preserves the low windows and the fixed nonlow windows, and the volume remains at least \(c''h^k\). Finally remove \(V_{i,r}\setminus K_{i,r}\). By (1) and (2) the removed volume is \(o(h^k)\). This proves the step.

Take \(k=m-1\), all other representatives low, and \(\theta=\rho=1/(4m)\). The asserted positive volume has \(H\le h/4<h=\min_Q H\), a contradiction. The origin is thus recovered within \(O(e)\), and convexity with the high scaffold completes both Hausdorff inclusions for every proper block.

## 3. Sharpness and boundary

On every proper branch take the usual \(d\)-simplex, clip a high vertex corresponding to one representative at depth \(t\), and push forward by the chosen coordinate-copying map plus \(t^{d+1}\mathrm{Id}\). Each normalized measured marginal changes by \(O(t^d)\): the cut removes fraction \(t^d\), and the invertible perturbation changes bounded polynomial integrands by \(O(t^{d+1})\). The clipped representative support falls by order \(t\), giving the matching lower example with positive, vanishing competitor volume. This is the previously frozen in-plane obstruction.

For \(m=d\), equation (2) at the final induction would instead require \(\delta/h^{d+1}\to0\). The sharp cap-free reference result already gives \(O(\delta^{1/(d+1)})\), and clipping the all-low vertex followed by axis-wise matching the first two moments gives the matching residual \(O(t^{d+1})\): the influence polynomial vanishes at zero and the deleted mass is \(O(t^d)\). Thus the loss genuinely changes only at the full-dimensional branch.

Companion dependencies: [within-block consistency](simplex-transverse.md), [scalar low support](simplex-low-end.md), and the [global modulus and all-low clip](simplex-global.md).
