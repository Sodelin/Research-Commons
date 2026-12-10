# Smooth quartic target: the Gardner four fail, but any fifth fourth moment decides it

**Claim.** Let the old four X-rays be those with normal forms \(x,y,2x+y,-x+2y\), the fixed Gardner menu. Define \(a=3x+y,\ b=x-3y,\ A=21/2\), and
\[
K=\{(x,y): |a|,|b|<A,\ (A^2-a^2)(A^2-b^2)\ge100\}.
\]
This is an explicit compact nonelliptic real-analytic convex body with positive curvature. It has a different measurable competitor with exactly the same old four full X-rays and positive boundary clearance of the change. Nevertheless, for **every** fifth normal \((u,v)\ne(0,0)\) not proportional to any old normal, if a measurable competitor has the same old four X-rays and the same single scalar \(\int (ux+vy)^4\,1_K(x,y)\,dx\,dy\), it equals \(K\) almost everywhere. No lower-degree directional moment can serve as the additional information, because all such moments already follow from the four old X-rays. In particular **any** fifth full X-ray restores uniqueness against all measurable sets for this particular target. This does not say that five directions determine every convex body.

## Smooth and strictly convex geometry

In the open \((a,b)\)-square, take \(\ell(a,b)=\log(A^2-a^2)+\log(A^2-b^2)\). It is strongly strictly concave since each summand has second derivative \(-2(A^2+t^2)/(A^2-t^2)^2<0\). It tends to \(-\infty\) near the square boundary and its only critical point is \(0\), where the product is \(A^4>100\). Thus the superlevel \(\ell\ge\log 100\) is compact with a regular analytic boundary and positive curvature (negative tangential Hessian of \(\ell\), gradient nonzero). These properties are preserved by the inverse linear change. In these coordinates \(K\) has the square symmetries, so an ellipse would be a circle. At common radius \(r>0\) within the square, the diagonal product is \((A^2-r^2/2)^2\), larger than the axial product \(A^2(A^2-r^2)\) by \(r^4/4\). At the positive axis-boundary radius the corresponding diagonal point is interior, excluding a circle.

## Exact four-view competitor

Use the following previously published centre sets:
\[
\begin{aligned}
 F={}&\{(-4,2),(-3,-1),(-2,-4),(-1,3),(1,-3),(2,4),(3,1),(4,-2)\},\\
 G={}&\{(-4,1),(-3,-2),(-2,3),(-1,-4),(1,4),(2,-3),(3,2),(4,-1)\}.
\end{aligned}
\]
Their four projection multisets match exactly (the two axial lists are \(-4,-3,-2,-1,1,2,3,4\); the two oblique lists are \(-8,-7,-6,-1,1,6,7,8\)). In \((a,b)\) coordinates the F centres are the four \((\pm10,\pm10)\) corners and four axial side-midpoints. Every G has one absolute coordinate 11 and the other at most 7. On a Euclidean disk of radius \(1/1000\) in \((x,y)\), each transformed coordinate varies by at most \(\sqrt{10}/1000<1/100\). Thus F disks lie wholly inside \(K\), since \(A^2-(1001/100)^2=100499/10000>10\) in both factors; G disks lie wholly outside the square. They are disjoint (centres are distinct integer points). Removing F disks and inserting G disks gives the exact same four profiles: each disk profile is a common kernel translated by its centre's projected offset. The margin is strict for disk closures. The symmetric difference is \(16\pi/10^6\).

## Why one additional scalar restores uniqueness

Any measurable \(E\) with the old axial marginals equal to \(K\) is supported almost everywhere in
\[
 D=\{|3a+b|\le4A,\ |a-3b|\le4A\}.
\]
Indeed \(x=(3a+b)/10,\ y=(a-3b)/10\) and the two corresponding strips contain \(K\); equality of nonnegative pushforward measures rules out mass outside the strips. In \(D\) it is impossible to have both \(|a|>A\) and \(|b|>A\): if the signs agree then \(|3a+b|>4A\); if they disagree then \(|a-3b|>4A\). Consequently the degree-four polynomial
\[
 Q=(A^2-a^2)(A^2-b^2)-100
\]
has the correct strict sign throughout \(D\) off the null boundary of \(K\). In particular, for any such \(E\ne K\) a.e., \(\int_D Q(1_K-1_E)>0\).

The homogeneous degree-four binary forms have dimension five, and any five distinct real projective normals give five independent linear fourth powers: rotate coordinates to make all slopes finite and use the Vandermonde matrix on those distinct slopes, with nonzero binomial column factors. The old four already span each homogeneous degree \(0,1,2,3\) by the same argument. Therefore \(Q\) is a sum of polynomials of the old forms plus one scalar multiple of \((ux+vy)^4\), for any new normal as stated. If all these measurements coincide for \(K,E\), the sign integral is zero and \(E=K\) a.e.

**Exact new-direction coefficient and strict moment extremum.** Apply the linear functional \(\Lambda(P)=\sum_F P-\sum_G P\) to the quartic component \(a^2 b^2\). It gives \(40\,000-28\,072=11\,928\). It vanishes on the four old fourth powers, while
\[
 \Lambda((ux+vy)^4)=168\,\Pi(u,v),\qquad \Pi=uv(2u+v)(-u+2v).
\]
The latter is a homogeneous quartic divisible by the four distinct old-normal linear factors, and at \((u,v)=(1,1)\) its value is \(504\), fixing the factor \(168\). Thus the scalar coefficient in the sign certificate is exactly \(71/\Pi(u,v)\). For every \(E\) with all four old profiles, including any measurable competitor not built by equal disks,
\[
 \frac{71}{\Pi(u,v)}\int (ux+vy)^4(1_K-1_E)=
 \int_D Q(1_K-1_E)\ge0,
\]
strictly positive precisely when \(E\ne K\) a.e. This shows that \(K\) is the unique extremizer for each of these single moments, with the inequality orientation determined by the sector sign of the new normal. Degree four is minimal because all lower-degree moments have already been forced and the four-view counterexample exists.

**Provenance.** The finite F/G witness is reused from the [published earlier smooth target packet](https://github.com/Sodelin/Research-Commons/blob/f91f6c3dfe7645ea47b6c140cc7f88385e1ccefc/research/2026-12-10-proofbridge-two-view-bounds/README.md), which used an eighth-degree score and detected that particular competitor with any fifth. The present target is different (a quartic with its extraneous branches excluded by old measurement support); its fifth/moment repair excludes **all** measurable alternatives, not just the centre switch. The additive sign criterion itself is classical, as in [Kemperman's uniqueness paper](https://msp.org/pjm/1991/148-2/pjm-v148-n2-p06-s.pdf). [Gardner's update](https://faculty.gardner.wwu.edu/Update%20Version%203_0.pdf#page=6) records the original fixed-menu nonuniqueness and leaves Problem 2.8 open. Neither a universal menu claim nor literature priority for this specific construction is made.
