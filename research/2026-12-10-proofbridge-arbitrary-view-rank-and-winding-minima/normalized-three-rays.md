# Three normalized X-rays: exact generic moment rank

For \(N\ge4\), any fixed triple of distinct projective normals, and any degree \(d\ge1\), the probability-normalized moment map \(M_{k,n}/A\) has generic vertex rank exactly \(\min(2N,3d-1)\). Degree zero is constant. Hence the exact generic local Hausdorff-Lipschitz threshold is \(\lceil(2N+1)/3\rceil\). Below it, generic exact equal-data fiber dimension is \(2N-3d+1\), and no neighborhood is injective. For \(N=3\) the exact threshold is 3: covariance and area are linked and covariance-preserving rotation gives the degree-two obstruction, while [two normalized rays](normalized-two-rays.md) already suffice at degree three. This is local; no universal or global uniqueness is asserted.

The [raw arbitrary-menu rank theorem](arbitrary-menu-rank.md) gives normalized row rank \(3d-1\) whenever \(3d\le2N\), by target diffeomorphism \((A,M)\leftrightarrow(A,M/A)\). All remaining degrees at/above the threshold follow from a full column rank witness at its minimum \(d\). The proof below gives one with the mixed limit of three rays, namely \(\mathcal P_{d,3}=\{F:\deg F\le d,\deg_y F\le2\}\). Its rank then transports to any fixed triple by common angular coalescence and the homogeneous divided differences from the raw theorem. The augmented raw derivative-plus-volume rank test is the same as in the [full-mixed normalization note](normalized-full-mixed.md): if a linear moment test vanishes on all abstract height derivatives but has nonzero bulk integral, then an injective raw derivative gives a full normalized derivative.

## Common scaffold and rank setup

Take the triangle bounded by \(y=0\), \(y=1+x\), and \(y=1-x\), so \(x\in[-1,1]\). Its supporting sides are nonvertical, with distinct slopes. Place independent affine height-variation coordinates on subdivisions of each side as in the raw tile theorem. An auxiliary collinear subdivision is allowed; after building augmented rank, perturb the inserted heights outward to strict vertices. The kinematic trace map is then an isomorphism. No vertical support atoms occur.

The raw capacities are \(d+1,d,d-1\). At the normalized threshold \(d\ge3\). We will use \(\lfloor(3d-1)/2\rfloor\) scaffold cells, at least \(N\), and at most one fewer spare row than the raw count allows. Merge cells to reach exactly \(N\), at least one per side. Merging embeds the coarser height-variable space, so preserves injectivity and the extra annihilating row with nonzero bulk value. Tests on a side may be multiplied by the product of all preceding line factors, making the tile system triangular; their edge weight is strictly constant-sign in the open interval. A cell with affine variation has two scalar coordinates. The one-side polynomial-sign proof detects \(2n\) such variables with moments through degree \(2n-1\). The monic degree-\(2n\) weighted orthogonal polynomial to those cell variables exists uniquely and has two simple interior roots per cell.

## Even degree \(d\): the base singleton

Use the base \(y=0\) as the last side. The first and last capacities are odd; give the first side \(d/2\) cells, the second \(d/2\) cells, and the base \((d-2)/2\) cells. All tiles are one-side injective. Put \(D=d-2\ge2\), even, and \(B(x,y)=(y-1-x)(y-1+x)\). On the base the preceding-line weight is \(w(x)=1-x^2\). Let \(W\) be the monic degree-\(D\) polynomial orthogonal to all weighted affine cell variables on the base. The test \(F=BW\) has degree \(d\), \(y\)-degree 2, and annihilates every edge variation.

Collapse all but one base cell toward one endpoint \(a\in\{-1,1\}\) and let the remaining cell occupy the long interval. If only one cell was allocated, no collapse is necessary. Then \(W\to (x-a)^{D-2}Q(x)\), where \(Q\) is monic quadratic orthogonal to \(1,x\) on the full interval with weight \(w(x)|x-a|^{D-2}\). Indeed there are two roots in each shrinking cell, and the other two roots remain strict interior roots by passing the long-cell orthogonality to the limit, precisely as in the raw tile proof. The limiting quadratic is unique.

Let \(f(x)=1-|x|\) and \(g(x)=1+|x|\). The ratio of the bulk vertical integral of \(B\) to the base weight is
\[
R(x)=\frac1{f(x)g(x)}\int_0^{f(x)}(y-f(x))(y-g(x))\,dy
=\frac{f(x)}2-\frac{f(x)^2}{6g(x)}.
\]
It is strictly concave on \((-1,1)\): on each affine branch, \((f^2/g)''=2(f'g-fg')^2/g^3>0\); at the break \(f=g\), the two partial derivatives of the displayed ratio with respect to \(f,g\) are both \(1/6\), so the directional derivative agrees across the exchange of slopes. If \(L_Q\) is the affine secant of \(R\) through the two roots of \(Q\), then \(R-L_Q\) is strictly positive between them and negative outside, opposite to the sign of \(Q\). The affine secant contributes zero by orthogonality. Consequently
\[
\lim\int_P F \,dA
= \int_{-1}^1 |x-a|^{D-2}w(x) Q(x) [R(x)-L_Q(x)]\,dx<0.
\]
Thus a finite small collapse has the needed nonzero bulk value.

## Odd degree \(d\): the two mirror sides

Use the base as the first side, giving it \((d+1)/2\) cells. The other two sides are a single two-line tile with preceding factor \(y\) and relative degree \(D=d-1\), even. Give each \(D/2\) cells. Its \(2D+1\) tests are \(yH(x,y)\), with \(\deg H\le D,\deg_y H\le1\). Their restrictions after dividing out the weight \(y\) are all degree-\(\le D\) pairs matching at the sides' intersection: solve the affine-in-\(y\) interpolation by dividing their difference, which vanishes at the intersection, by the difference of the two lines. If a tile density is in the kernel, the dual of the matching equation says that its two weighted height-density functionals are opposite point evaluations at the intersection. Testing on each side by its monic degree-\(D\) orthogonal polynomial, nonzero at the endpoint because all roots are in the open cells, kills the evaluation coefficients. The individual sign tests then kill the side densities. Thus this rectangular tile is injective, with one surplus row.

Use mirror subdivisions, let \(W(r)\) be that monic orthogonal polynomial on the right side \(0\le r\le1\) with weight \(1-r\), and \(W(-x)\) on the left. Monicity on the left follows since \(D\) is even. The two agree at the top \(x=0\), so interpolate to an allowed \(H\), with \(F=yH\) annihilating all cell variables. Writing \(W_e,W_o\) for the even and odd polynomial parts,
\[
H(x,y)=W_e(x)+\frac{W_o(x)}{x}(1-y).
\]
Collapse all but the final right-side cell toward \(r=0\), and mirror the choice. Then \(W\to r^{D-2}(r^2-\alpha r+\beta)\) with the monic quadratic orthogonal to \(1,r\) under \(r^{D-2}(1-r)\); its two interior roots have positive sum \(\alpha\). Again this follows from root compactness and the final long-cell orthogonality.

By symmetry the bulk integral is twice its right-half value, where the upper boundary is \(y=1-r\). Hence
\[
\int_P F\,dA
=\int_0^1(1-r)^2\left[W_e(r)+\frac{1+2r}{3r}W_o(r)\right]dr.
\]
In the limit \(W_e=r^{D-2}(r^2+\beta)\) and \(W_o=-\alpha r^{D-1}\). Subtract the integral of the limiting \(W\) with weight \((1-r)^2\), which is zero by orthogonality to the affine test \(1-r\). The resulting value is
\[
-\frac{\alpha}{3}\int_0^1 r^{D-2}(1-r)^3\,dr<0 .
\]
Thus the finite mirror scaffold has the required bulk column.

## Return to actual measurements

In either parity, the raw height derivative is injective by the triangular tiles and the augmented matrix gains a column because of \(F\). After possible merging, perturb to a strict polygon and keep the rank by continuity. Then approximate the mixed tests in value and derivative using \(\epsilon\)-divided differences of the actual rays \(x+\epsilon a_i y\), \(i=1,2,3\). This transports by affine equivalence to any distinct triple. As all normalized moments are rational on the positive-area vertex chart, a nonzero maximal minor gives generic rank. At full rank the inverse function theorem gives local Lipschitz stability for the cyclically matched vertex distance and hence Hausdorff distance; below threshold the submersion theorem and invariance of domain give the fiber claims. Analytic proof, not Lean-compiled.
