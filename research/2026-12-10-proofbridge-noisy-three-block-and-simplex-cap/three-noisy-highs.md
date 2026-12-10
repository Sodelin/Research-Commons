# Three equally noisy high supports: sharp full modulus

For a proper \(m\)-block branch of the calibrated simplex problem let \(\delta\) be the normalized moment residual through degree three and \(\tau=\max_i|\max_Q x_i-1|\) over one representative per block. For arbitrary convex competitors,
\[
d_H(Q,S_\pi)\ \lesssim\
\tau+\delta^{1/\max(m+1,\,2m-2)}. \tag{1}
\]
The unconditional \(\delta^{1/d}\) bound also remains available. In particular for \(m=3\) this closes the **equally and independently noisy** case, without angular symmetry or a vertex cap. The worst-case full modulus under budgets \(\Delta>0\) for moments and \(T\ge0\) for high supports is sharply
\[
\boxed{\ \Delta^{1/4}+\min\{T,\Delta^{1/d}\}\ }.
\]
For \(d=4,m=3\) the first term already equals the unconditional rate; the support tradeoff improves it for \(d\ge5\). The general \(m\ge4\) estimate (1) is not asserted sharp. No volume floor.

The new ingredients are (i) symmetric-difference control of virtual cone slices, using a **union before Brunn–Minkowski** to prevent loss from eroding a small cap, and (ii) a bandwise perspective transfer, discarding bad source points in ambient volume before selecting a source slice.

## 1. Fixed sections yield a virtual cone in symmetric difference

Work in whitened coordinates; the body diameter and coordinate gradients are bounded, fixed internal sections have a uniform transverse inball, and true volumes scale with the marginal density by the fixed coarea factor. Choose fixed \(0<a<b<1\), e.g. \(a=1/4,b=3/4\), in measured coordinate \(i\), and put \(n=d-1\). Write \(K_t=Q\cap\{x_i=t\}\) throughout this section. At \(a,b\) and their midpoint, the fitted scalar cone has endpoint \(B_i=1+O(\delta)\), and the \(n\)-th roots of true section volumes match a common positive multiple of \(B_i-t\) up to \(O(\delta)\). In particular sectional volumes are comparable.

Convexity places \((K_a+K_b)/2\) in the midpoint section; its weighted Brunn–Minkowski deficit is \(O(\delta)\). Apply Figalli–Maggi–Pratelli, [A refined Brunn–Minkowski inequality for convex sets](https://www.numdam.org/article/AIHPC_2009__26_6_2511_0.pdf), Theorem 1, to the two half-scaled sections, identified with a common transverse space. Its relative symmetric-difference asymmetry is at most a dimension-only constant times the square root of the deficit when their sizes are comparable. Thus \(K_b\) is within symmetric difference \(O(\sqrt\delta)\) of a translate of the section obtained by scaling \(K_a\) to the volume of \(K_b\). The scale can be replaced by
\[
\lambda=(B_i-b)/(B_i-a)
\]
at an additional \(O(\delta)\) volume cost (center the dilation about an interior point). Accordingly choose the virtual apex \(v_i\) of height \(B_i\) so the resulting virtual cone \(C\) has \(C_a=K_a\) and \(|C_b\triangle K_b|=O(\sqrt\delta)\). The apex is bounded, since the fitted scale is bounded away from one and the two fixed sections overlap after the matching.

Let \(p_i\) be an actual high point, with its own error \(\tau_i\). The homothetic image of \(K_a\) toward \(p_i\) at height \(b\) is contained in \(K_b\), and its volume differs from that of \(K_b\) by \(O(\tau_i+\delta)\) by the actual-versus-fitted high levels. Its ratio differs from \(\lambda\) by \(O(\tau_i+\delta)\). After making the two ratios equal at that additional volume cost, the model image and actual image differ only by translation. For any bounded convex body with a uniform inball, the symmetric difference with a translate by \(z\) is at least \(c\min(1,\|z\|)\): slice parallel to \(z\) over a fixed transverse subball where interval lengths are bounded below. Comparing translations therefore gives \(\|v_i-p_i\|=O(\sqrt\delta+\tau_i)\) (the apex coefficients are bounded away from zero). The [noisy-high apex estimate](noisy-apex-and-outer.md) gives the same bound on all off-block physical coordinates of \(v_i\). This step uses the virtual apex only as a map, not as a point of \(Q\).

## 2. A union inequality transfers the measure comparison down to a low slice

For \(0<r<a/2\) in the actual/fitted support put \(\mu=(a-r)/(b-r)\). In the following inequalities use the affine-space identification at heights \(r,a,b\), so each weighted combination lies in the correct hyperplane. The intersection \(I=K_b\cap C_b\) loses only \(O(\sqrt\delta)\) of \(C_b\)'s volume. Exact convexity gives \((1-\mu)K_r+\mu I\subset K_a\); exact homothety gives \((1-\mu)C_r+\mu I\subset C_a=K_a\). Hence
\[
(1-\mu)(K_r\cup C_r)+\mu I\subset K_a .
\]
Apply ordinary Brunn–Minkowski to the compact, not necessarily convex union and the intersection \(I\). It yields
\[
|K_r\cup C_r|^{1/n}
\le \frac{|K_a|^{1/n}-\mu |I|^{1/n}}{1-\mu}
\le |C_r|^{1/n}+O(\sqrt\delta).
\]
The last equality with \(I=C_b\) holds for the homothetic model. Therefore
\[
|K_r\setminus C_r|=O(\sqrt\delta),\qquad
|K_r\triangle C_r|\lesssim \sqrt\delta+\delta/r^2. \tag{2}
\]
For the second inequality also use that \(|K_r|\) differs from \(|C_r|\) by \(O(\delta/r^2)\) in the regime \(r\gg\delta\), \(\delta/r^2\to0\), by the tangent-fit weighted bound and the fitted cone volume in the model. The estimate is uniform over fixed compact bands below \(a/2\), there giving \(O(\sqrt\delta)\). Importantly (2) adds the low density deficit **linearly**, rather than putting it under a square root.

## 3. Bandwise transfer and sharpness

Let \(h=\min_Q\sum_{i\ {\rm rep}}x_i>0\) be a putative missing-origin depth along a sequence with
\[
h\gg \tau+\delta^{1/\max(m+1,2m-2)} .
\]
This is the only obstruction to low-vertex recovery at this scale by the low-coordinate floors and within-block thickness. In particular \(h\to0\), \(h\gg\tau+\sqrt\delta\), and for each \(k\le m-1\) we have
\[
\sqrt\delta=o(h^k),\qquad \delta/h^2=o(h^k). \tag{3}
\]

Run the usual positive-volume low-coordinate induction, but establish it uniformly for the distinguished height \(r=\theta h\), with \(\theta\) in any fixed compact subset of \((0,\infty)\). At stage \(k\) seek volume \(\gtrsim h^k\) in a distinguished i-section, with \(k\) other representative coordinates in windows \(|x_j|\le \rho h\), and remaining representatives in arbitrary fixed windows near positive values with sum \(<1\). For \(k=0\), obtain the corresponding point in \(C_r\) by taking a fixed i-section at level \(a\), choosing the representative coordinates there by interiority in the limiting simplex projection, and projecting from \(v_i\). A uniform transverse inball in the model section supplies a fixed positive volume inside the windows; discard (2), which is \(o(1)\).

For the step to \(k\ge1\), use a source distinguished j-coordinate in a whole band \([\theta' h,2\theta' h]\), with \(\theta'>0\) fixed sufficiently small. By the prior stage and coarea, the source region has ambient volume \(\gtrsim h^k\), with its target coordinate \(x_i\) in a fixed small band about a chosen \(a_0\in(0,a/2)\), and the other nonlow coordinates near \((1-a_0)w_\ell\) for target centers \(w_\ell\). Previously low coordinates have a smaller prescribed tolerance. By the fixed-band part of (2), discard from the source all points lying outside the corresponding virtual i-cone, at ambient cost \(O(\sqrt\delta)=o(h^k)\). Coarea in \(x_j\) now finds a single source height with sectional volume \(\gtrsim h^{k-1}\) **inside** that virtual i-cone.

Send that slice from \(v_i\) to the target height \(r=\theta h\). Its central perspective has sectional Jacobian \(\asymp h\): the source hyperplane is at distance \(\asymp h\) from the apex because \(x_j(v_i)=O(\tau+\sqrt\delta)=o(h)\), the target is at distance \(\asymp1\), and the perspective factor is bounded. All images are in the exact model section \(C_r\). With sufficiently small fixed source windows and \(\theta'\), the image preserves the target nonlow windows and meets all \(k\) low tolerances, using the same off-block apex bound. Its volume is \(\gtrsim h^k\); discard \(C_r\setminus K_r\) via (2) and (3). This completes the induction, uniformly at the stated target heights.

At \(k=m-1\) take all representatives low and choose \(\theta=\rho=1/(4m)\). The resulting sum is at most \(h/4\), a contradiction. Thus the origin bound in (1) follows. The [high apex and outer estimates](noisy-apex-and-outer.md) are already \(O(\sqrt\delta+\tau)\) by the actual-apex projective method with noisy supports, giving full Hausdorff (1).

For \(m=3\), the [all-low clipping family with exact highs](https://github.com/Sodelin/Research-Commons/tree/003ac637a7bd4c94470e44f09a5e603cfe6aabac/research/2026-12-10-proofbridge-exact-high-support-block-rates/matching-lower.md) gives the matching order \(\Delta^{1/4}\). A [high clip in one block with a balanced rank-filling perturbation](lower-examples.md#high-cap-clip) has moment order \(t^d\), measured maximum discrepancy \(t\), and distance order \(t\), with the others exact. Taking \(t\) a small constant times \(\min(T,\Delta^{1/d})\) supplies the other matching order. The maximum of these lower examples agrees up to constants with the boxed sum.
