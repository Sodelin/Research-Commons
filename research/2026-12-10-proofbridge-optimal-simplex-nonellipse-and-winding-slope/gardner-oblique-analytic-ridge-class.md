# An explicit analytic class uniquely determined by a fixed Gardner triple

## Statement and scope

Use the X-ray **normal forms** \(x,y,v=(2x+y)/\sqrt5\). Their fibre directions are, respectively, \((0,1),(1,0),(-1,2)\), three of Gardner's fixed four. Write \(c=2/\sqrt5,\ s=1/\sqrt5\), and \(\alpha=\arctan(1/2)\), so \(v=cx+sy\). Let \(f,g\) be holomorphic on a neighbourhood of the closed complex disk of radius \(100\), real-valued on the real axis there, and sufficiently uniformly close to the identity on that disk. Apply the coordinatewise warp \((x,v)\mapsto(f(x),g(v))\) to the unit Euclidean disk in these two linear coordinates, then map back to \((x,y)\). The result \(K_{f,g}\) is a compact real-analytic convex body of positive curvature, uniquely determined among **all measurable sets** by these three prescribed parallel X-rays. This is an infinite-dimensional local class parametrized by two analytic functions; it is not a neighbourhood of the disk in the space of all convex bodies.

In particular, the explicit cubic family
\[
K_a=\{(\xi+a\xi^3,\ \eta-2a\xi^3):\ \xi^2+\eta^2\le1\},\qquad 0<a\le1/1000
\]
has these properties. Each member is nonelliptic, and every pair selected from the fixed four directions fails: the body has a positive-gap measurable competitor for each such pair. Two of the available triples are proven to work. Its three-direction certificate below uses only two simple polynomials and the inverse of one strictly monotone cubic. This discriminates the effect of adding the third oblique direction on the same targets.

## Analytic inversion on the circle

The warped boundary has
\[
 x(\theta)=f(\cos\theta),\qquad v(\theta)=g(\cos(\theta-\alpha)),\qquad
 y(\theta)=(v(\theta)-c x(\theta))/s.
\]
The construction is an analytic diffeomorphism on a neighbourhood of the original disk for small real perturbations since \(f'\) and \(g'\) are strictly positive there. Put \(F(\theta)=1-x(\theta)^2-y(\theta)^2\) on the boundary. If the size of the complex uniform warp is \(\delta\), this periodic function is holomorphic and \(O(\delta)\) in the closed strip \(|\Im\theta|\le5\): the arguments have modulus at most \(\cosh 5<100\), and the identity warp gives zero by \(\cos^2\theta+\sin^2\theta=1\), also for complex \(\theta\). Its real Fourier coefficients \(F=C_0+\sum_{n\ge1}(C_n\cos n\theta+D_n\sin n\theta)\) are therefore \(O(\delta e^{-5n})\) by contour shifting.

For every positive \(n\),
\[
 |\sin(n\alpha)|\ge5^{-n/2}.
\]
Indeed \(\sin(n\alpha)=\Im[(2+i)^n]/5^{n/2}\). Its numerator is an integer and cannot be zero: otherwise \((2+i)^n=(2-i)^n\); reducing in \(\mathbb F_5\) by the ring homomorphism \(i\mapsto3\) gives \(0=4^n\), impossible. Define Chebyshev series \(A,B\) by
\[
 B_n=D_n/\sin(n\alpha),\qquad A_n=C_n-B_n\cos(n\alpha),\qquad
 A(z)=C_0+\sum_{n\ge1}A_n T_n(z),\quad B(z)=\sum_{n\ge1}B_n T_n(z).
\]
The elementary recurrence for \(T_n\) gives \(|T_n(z)|\le7^n\) for \(|z|\le3\). Since \(7\sqrt5 e^{-5}<1\), both series converge analytically and are \(O(\delta)\) on that disk, with the same estimate for their first two derivatives on any smaller disk. Expanding \(\cos(n(\theta-\alpha))\) now gives the exact boundary identity
\[
 F(\theta)=A(\cos\theta)+B(\cos(\theta-\alpha)).
\]

## Additive certificate and geometric guards

On the fixed square \(D=[-3/2,3/2]^2\) define
\[
 Q(x,y)=1-x^2-y^2-A(f^{-1}(x))-B(g^{-1}(v)).
\]
Here \(f^{-1}\) and \(g^{-1}\) denote the increasing real inverses; all needed arguments lie in \([-9/4,9/4]\) since \(|v|\le(9/2)/\sqrt5<9/4\). Their inverse values lie in \([-5/2,5/2]\) for small \(\delta\), with uniform \(C^2\) control by Cauchy estimates and the inverse derivative formulas. Consequently \(Q=1-x^2-y^2+O(\delta)\) in \(C^2(D)\). In particular \(Q(0)>0\), \(Q<0\) on the square boundary, and its Hessian is uniformly negative definite when \(\delta\) is sufficiently small. Its zero set is consequently the smooth boundary of a compact strictly convex set with positive curvature: a gradient zero at a boundary point would make it a global maximum, whereas \(Q(0)>0\); restricted Hessian along any tangent is strictly negative. The warped circle is an embedded closed curve in \(\operatorname{int}D\), and the Fourier identity puts it in that zero set. The zero set is one smooth connected oval (equivalently there is one outward radial crossing on every ray from zero). The inclusion of the embedded warped circle in this connected one-manifold is both open and closed, so they coincide. The warped disk is its bounded interior plus boundary. Thus \(Q>0\) inside \(K_{f,g}\) and \(Q<0\) on \(D\setminus K_{f,g}\).

Every measurable \(E\) with the same three X-rays lies in \(D\) up to a null set by the two axial projection supports. The ridge terms of \(Q\) are bounded on \(D\), and the measured pushforwards give \(\int_D Q(1_K-1_E)=0\). The integrand is nonnegative everywhere and is positive on any nonnull symmetric difference away from the null boundary. Therefore \(E=K\) almost everywhere. On the polynomial-ridge dual from the previous cadence this same property follows by uniform polynomial approximation of the bounded analytic ridge terms, followed by increasing positive scaling of the strict sign separator.

## Closed certificate and explicit guards for the cubic family

Let \(f_a(u)=u+au^3\), \(g(u)=u\), \(A_a(u)=a[-(5/6)u^4-(8/3)u^2+43/48]-5a^2u^6\), and let
\[
 P_a(w)=a[w^4/6-w^2/3-35/48],\qquad Q_a(x,y)=1-x^2-y^2-A_a(f_a^{-1}(x))-P_a(2x+y).
\]
The identity on the warped unit circle is exact in rational arithmetic. One way to check it is to put \(\xi=\cos\theta,\eta=\sin\theta\) and note \(2x+y=2\xi+\eta\) after the cubic warp. The boundary error before correction is \(-2a\xi^4+4a\xi^3\eta-5a^2\xi^6\). Its sine terms are \(a\sin(2\theta)+(a/2)\sin(4\theta)\). Taking \(\sin2\alpha=4/5,\sin4\alpha=24/25\) puts \((5a/4)T_2(v)+(25a/48)T_4(v)=P_a(2x+y)\) in the oblique ridge and the remaining even terms in \(A_a(\xi)\). Alternatively, directly subtract \(A_a(\xi)+P_a(2\xi+\eta)\) and reduce by \(\xi^2+\eta^2-1\).

The following bounds hold throughout \(D\) for \(0<a\le10^{-3}\). Write \(u=f_a^{-1}(x)\); then \(|u|\le1.5,\ |u'|\le1,\ |u''|\le9a\). Direct differentiation gives \(|A_a|<12a,\ |A_a'|\le20a+228a^2,\ |A_a''|\le28a+760a^2\). Thus \(|(A_a\circ f_a^{-1})''|<29a\). In the \(v\)-coordinate the oblique ridge is \(a[(25/6)v^4-(5/3)v^2-35/48]\). On \(|v|\le3\) its sup norm is \(<354a\) and second derivative is bounded by \(454a\). Since \(v\) has unit gradient, the total Hessian error in \(Q_a\) is at most \(483a<1/2\). Its sup-norm error from \(1-x^2-y^2\) is at most \(366a<1/2\). The general geometric and X-ray integration arguments therefore apply for the explicit rational range \(0<a\le1/1000\), independent of how small the qualitative complex-disk theorem requires.

Since the warp is odd, \(K_a\) is centrally symmetric about \(0\). At \(x=f_a(\xi)\) its vertical chord midpoint is \(-2a\xi^3\). A centred ellipse's vertical chord midpoint is linear in \(x\), as follows by completing the square in its quadratic equation. Here the midpoint is not linear in \(x\): its derivative at zero is zero but it is not identically zero. Thus \(K_a\) is no ellipse.

## Every pair fails; two prescribed triples work

Let \(w=(-x+2y)/\sqrt5\) be the remaining Gardner normal form. The fixed proof with \(Q_a\) used \(x,y,v\), but \(x^2+y^2=v^2+w^2\), so the *same* certificate also uses only \(x,v,w\). We do not assert what happens with the other two triples.

For any nonorthogonal pair of the four unit normals, change the sign of one form if needed so their inner product is \(\rho>0\). Here \(\rho\) is either \(1/\sqrt5\) or \(2/\sqrt5\). In that pair of normal coordinates use the four grid vertices \((\pm t,\pm t)\) with \(t=\sqrt{(1-\rho^2)/2}\). By inverting the \(2\times2\) Gram matrix, their squared Euclidean radii are \(1-\rho\) for equal-sign vertices and \(1+\rho\) for the other two. All therefore lie in \(D\), since their norms are at most \(\sqrt2<3/2\). Their unwarped \(Q_0=1-x^2-y^2\) values are \(+\rho\) and \(-\rho\), respectively. The uniform error \(366a\le0.366<1/\sqrt5\) proves that the same-sign pair lies strictly inside \(K_a\) and the other pair strictly outside. The resulting signed parallelogram is an exact equal-pair switch for the two selected projections.

The orthogonal pair \(x,y\) has a separate strict switch. Put \(r=\sqrt3/2,\ x_+=f_a(1/2),\ x_-=-x_+\). The two vertical chords have radius \(r\), with midpoints \(-a/4\) at \(x_+\) and \(+a/4\) at \(x_-\). The centres \((x_+,-r),(x_-,r)\) are strictly inside while \((x_+,r),(x_-,-r)\) are strictly outside.

For the other orthogonal pair \(v,w\), the warp leaves \(v=v_0\) and gives \(w=w_0-\sqrt5\,a\xi^3\), where \(\xi=cv-s w_0\). At fixed \(v\) this is strictly increasing in \(w_0\). At \(v=1/2\) the original endpoints \(w_0=\pm r\) both have \(\xi=(1\mp r)/\sqrt5>0\), so both endpoints move a strictly positive distance down by at most \(\sqrt5 a\). It follows that in \(v,w\) coordinates \((1/2,-r)\) is strictly inside and \((1/2,r)\) strictly outside. Central symmetry gives the opposite assignment at \(v=-1/2\). This supplies the second orthogonal exact switch.

In all six cases remove disjoint equal-radius balls at the two interior centres and insert their translates at the two exterior centres. Choose the radius smaller than the finite boundary clearance and half the least separation. The two selected pushforwards are unchanged, and the modification stays at a positive distance from the boundary. Since two particular triples restore uniqueness, exactly three directions are needed **from this fixed menu** for \(K_a\).

## Optional stability bound against arbitrary measurable competitors

For \(K_a\) and the measured triple \(x,y,v\), write \(e=\sum_i\|(L_i)_\#[(1_{K_a}-1_E)\,dx]\|_{\rm TV}\) for a finite-area measurable \(E\), with total variation in the mass-norm convention. If \(E\subset D\) up to null sets, then
\[
 |K_a\triangle E|\le 2\sqrt{6\pi e}.
\]
Indeed \(Q_a\) has the correct sign on the symmetric difference, and each of its three separate ridge terms has sup norm at most \(9/4\) on \(D\). Hence \(\int_{K_a\triangle E}|Q_a|\le (9/4)e\). Also \(Q_a\) is even, so its derivative at zero vanishes, and \(\operatorname{Hess}Q_a\le-(3/2)I\). Along each radial line its derivative with respect to squared radius is therefore at most \(-3/4\). Polar integration gives \(|\{x\in D:|Q_a(x)|\le\tau\}|\le 8\pi\tau/3\), since the squared-radius interval contributes at most \(8\tau/3\) per angle. Thus \(|K_a\triangle E|\le(8\pi/3)\tau+(9/4)e/\tau\), whose minimization yields the displayed bound. For arbitrary \(E\), the axial marginal errors bound the area outside \(D\) by \(e\). Restricting \(E\) to \(D\) increases the summed error by at most three times that area, yielding \(|K_a\triangle E|\le e+4\sqrt{6\pi e}\). This is an upper stability bound, not an optimal exponent claim.

## Attribution and limits

The additive/sign-separator criterion is classical, not claimed here: see [Fishburn et al., Sets Uniquely Determined by Projections on Axes I](https://epubs.siam.org/doi/10.1137/0150017) and [Kemperman, Sets of uniqueness and systems of inequalities having a unique solution](https://msp.org/pjm/1991/148-2/pjm-v148-n2-p06-s.pdf), pp. 276–280. Gardner's [Problem 2.8 update](https://faculty.gardner.wwu.edu/Update%20Version%203_0.pdf#page=6) allows a nonunique measurable target for the full fixed menu and still leaves the original statement open. The explicit analytic warped-disk construction, its simple fixed-triple discriminator, and closed coefficient certificate are supplied here with hand proofs; a targeted primary-source search did not settle priority for this particular class. The scope does not include every perturbation of a disk or a general answer to Gardner 2.8, and no Lean execution is claimed.

### Explicit support envelope for the second triple

In the cubic case and for \(0<a\le 1/1000\), the body's projected supports satisfy \(|v|\le 1\) and \(|w|\le 1+\sqrt5\,a\), where \(w=(-x+2y)/\sqrt5\). A measurable competitor with the same two marginals is in the corresponding strip intersection almost everywhere. Inverting this orthogonal coordinate pair gives \(|x|\le 3/\sqrt5+a\) and \(|y|\le 3/\sqrt5+2a\), both below \(3/2\). Thus the same separator sign argument on the fixed certificate square applies to the triple \(x,v,w\); it requires no unstated bounds on the competitor.
