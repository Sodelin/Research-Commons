# A continuum of four-ray menus obstructs degree-six Lipschitz stability at strict central hexagons

For every quartet of distinct projective measurement normals with larger cyclic cross ratio in the closed rational interval **[2.5923, 2.6392]**, there is a strict centrally symmetric reference hexagon at which its degree-six directional moment data have no local pairwise inverse Hölder estimate of exponent greater than \(1/3\). In particular, the degree-six local Lipschitz theorem for Gardner's original quartet cannot be extended to all four-ray menus that avoid the classical full-profile obstruction ratios \(2,3,4\). The proof actually covers a slightly larger closed interval of explicitly specified algebraic endpoints; it does not claim these endpoints are maximal.

For instance the menu \(\{0,\infty,1,13/5\}\) in projective slope coordinates is in the bad interval. Its full profiles still determine all planar convex bodies by the rational-cross-ratio uniqueness result of [Gardner and Gritzmann, Discrete tomography: determination of finite sets by X-rays](https://doi.org/10.1090/S0002-9947-97-01741-8), Theorem 6.2(i) with its proof using Theorem 4.5 and Proposition 6.1. Taking normals instead of X-ray directions only performs a projective rotation, and an affine transformation transports full-profile uniqueness. Thus this is a separation between low-moment stability and exact uniqueness from full profiles, not a full-profile ambiguity claim.

## 1. Connect the two diagonal exceptional shapes by a whole singular arc

Use the preceding all-central odd tangent result's notation. Normalize the three positive turning determinants by \(p+q+r=1\) and order them \(p\ge q\ge r\). The degree-one and degree-three odd matrix becomes singular precisely when
\[
 s_2=\frac{45s_3+2s_3^2}{5-6s_3},\qquad s_j=e_j(p,q,r).
\]
With \(w=s_3\) and that value of \(s_2\), take \(p,q,r\) to be the ordered roots of \(x^3-x^2+s_2x-w\). Its discriminant is
\[
 \frac{4w(2w^2-29w+1)(4w^3-560w^2-3575w+125)}{(6w-5)^3}.
\]
The two polynomial factors in parentheses have respectively exactly one root \(w_0,w_1\) in \((0,1/27)\), with \(w_0<w_1\); the exact script checks this by rational isolation. On \((w_0,w_1)\) their signs are negative and positive, respectively, so the cubic discriminant is positive. At the two endpoints it is zero. The roots are positive throughout the closed interval: their sum is 1 and their product and second elementary symmetric sum are positive; if there were two negative roots with sum \(s<0\), then their product is at most \(s^2/4\) and the full second symmetric sum would be at most \(s^2/4+s(1-s)<0\). Thus the ordered roots remain continuous and recover an arc of strict normalized shapes
\[
 a=(p+q)/(q+r),\qquad b=(p+r)/(q+r).
\]
This argument does not rely on following numerically sampled points.

At \(w_0\), the shape is the earlier diagonal exceptional reference \(a=b=c_0\), \(c_0=(1+\sqrt{17})/4>1\), solving \(2c^2-c-2=0\). Its largest turn is \(p\) and its other two turns agree. At \(w_1\), use the other diagonal exceptional reference \(a=b=c_1<1\) with \(20c_1^3-11c_1-2=0\), \(c_1>1/2\); its two larger turns agree. Relabel its first three vertex directions to \(C,-A,-B\), so the ordered-turn canonical form becomes \(a=1/c_1,b=1\). These endpoint assignments can be verified exactly by substituting \((2c_i-1)/(2c_i+1)^3\) into the respective discriminant factor, and the script does so with rational isolating intervals.

## 2. Follow the two pertinent continuous quartet invariants

Over the entire closed arc, the preceding exact odd-tangent interval certificate proves that the odd degree-one/three matrix has rank five, and that its nonzero odd quintic has five distinct real roots, all finite in the fixed angular chart
\[
 U=1-z/2,\qquad V=z.
\]
The fixed signed-cofactor velocity used by that proof, its quintic, and its five angular roots in increasing \(z\) order vary continuously along the arc. Simplicity and a nonzero leading coefficient in that chart prevent any switching or passage through its infinity.

For \(j=0,1\), delete root \(j\) (in zero-based increasing order), and let \(R_j(w)\) be the larger cyclic cross ratio of the other four. It is continuous, since for four distinct ordered real points the ordinary cyclic ratio and its complement \(r/(r-1)\) are continuous and the larger is their maximum. At \(w_0\), let \(\alpha_j=R_j(w_0)\); at \(w_1\), let \(\beta_j=R_j(w_1)\).

The exact endpoint replay regenerates the two diagonal quintics from their algebraic null velocities, confirms all root brackets by exact signs in the small algebraic fields, and gives the following enclosures (decimal presentation of exact rational comparisons):
\[
\begin{array}{c|c}
 \alpha_0 & (2.59219721230,\ 2.59220252014)\text{ approximately}\\
 \beta_1 & (2.61283065803,\ 2.61283371440)\text{ approximately}\\
 \beta_0 & (2.63176576461,\ 2.63176964015)\text{ approximately}\\
 \alpha_1 & (2.63925972742,\ 2.63926220276)\text{ approximately}.
\end{array}
\]
For reproducibility of the order conversion: in the first diagonal model, the slope order is unchanged by moving to the \(z\) chart because all roots have slope greater than \(-2\). In the second diagonal model, start with old slope \(s=V/U\); the relabeling to \(C,-A,-B\) and the fixed chart give \(z=2/(1+2c_1(1-s))\). Its pole is between the fourth and fifth old roots. Accordingly the new increasing order is old indices \((4,0,1,2,3)\); \(R_0,R_1\) at this endpoint are computed by deleting old indices 4 and 0. Taking the larger cyclic ratio is invariant under that reorder.

The exact inequalities include \(\alpha_0<2.5923\), \(\alpha_1>2.6392\), and \(\alpha_0<\beta_1<\beta_0<\alpha_1\). By the intermediate value theorem, \(R_0\) covers \([\alpha_0,\beta_0]\), and \(R_1\) covers \([\beta_1,\alpha_1]\). Their union contains \([\alpha_0,\alpha_1]\), in particular the displayed rational closed interval.

## 3. Convert each quartet into a local stability obstruction

For a target menu with larger cyclic ratio in the covered interval, choose a shape on the arc and the corresponding quartet of quintic zeros. Equal larger cyclic ratios mean equivalent real projective quartets, so an invertible linear affine frame carries the fixed measured normals to these zero lines. Move the nonzero opposite-equal null velocity along with the reference.

It annihilates the complete directional degree-one and degree-three derivatives, and the measured degree-five derivatives vanish by selection of the quartet. Its even derivatives, including degree six, vanish by central parity. The two strict nearby polygons formed by the positive and negative small perturbations have Hausdorff distance at least \(c|t|\), because a suitable direction still exposes a vertex with nonzero velocity. Their measured moment differences through degree six are \(O(|t|^3)\): the moments are polynomial in the vertex perturbation parameter, the symmetric comparison cancels its even powers, and the linear terms vanish. Thus no pairwise inverse Hölder estimate with exponent \(>1/3\) can hold.

For the particular checked endpoint menus, degree seven is also sufficient, so their exact local Lipschitz cutoff is 7. Indeed, for both diagonal exceptional shapes the earlier exact replay gives a one-dimensional odd degree-one/three kernel and shows its degree-five and degree-seven polynomials have just one common projective root. Four distinct measured roots cannot all be common. The even tangent at these nonregular affine-reflection references is already detected through degree four at any nonharmonic quartet. Their larger ratios here are all greater than 2, so they are nonharmonic. The local full-rank implication applies to unrestricted strict nearby competitors, as in the preceding notes. **For interior ratio values the present construction is only a degree-six obstruction, not a claim that degree seven always suffices there.**

## Exact check and dependencies

The standalone endpoint source, Python 3 and SymPy only, prints PASS singular-arc endpoints, exact angular root isolation, and overlapping bad-ratio intervals. It recomputes the diagonal degree-one/three determinant and quintics from actual boundary moment integrals. The fact that the five roots remain simple and finite along the entire closed arc uses the separately deposited all-central odd-tangent interval certificate (either the original \(7/5,4\) or the tightened \(3/2,3\) version). The endpoint sufficiency through degree seven uses the earlier affine-reflection diagonal gcd replay. No Lean or maximality claim is made.
