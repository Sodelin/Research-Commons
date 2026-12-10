# Sharp joint noisy-high modulus on every proper block

Fix a proper \(m\)-block branch (\(2\le m<d\)) of the calibrated simplex moment problem. Let \(\delta\) be the maximum normalized residual through degree 3. For one representative per block let \(\tau=\max_i|\max_Q x_i-1|\). Then for **arbitrary convex competitors**,
\[
d_H(Q,S_\pi)\lesssim \delta^{1/(m+1)}+\tau ,
\]
in addition to the unconditional \(O(\delta^{1/d})\) bound. Thus with budgets \(\Delta>0,T\ge0\) the sharp worst-case full modulus is
\[
\boxed{\ \Delta^{1/(m+1)}+\min\{T,\Delta^{1/d}\}\ }.
\]
All representative highs may be noisy; no cap, angular symmetry, or volume floor. This closes the remaining \(m\ge6\) cases and supersedes the virtual symmetric-difference rates for all \(m\). The proof uses only the elementary Brunn–Minkowski inequality for the low-corner step, not quantitative Brunn–Minkowski.

The previous final-cap argument used a cap at a fixed i-height to **contradict complete absence** of points at a low i-height. The key is to apply the same argument to **only the bad part** of the low section. Its Minkowski sum misses the cap, and Brunn–Minkowski then bounds the bad part's volume. This propagates substantial real low-coordinate sections at every stage, without any virtual cone or shape-distance loss.

## Setup and reduction

Work in whitened coordinates, keeping \(x_i\) as the original affine calibrated coordinate functions. The gradients have norms bounded above and away from zero; the body is uniformly bounded and has a uniform inball. Fixed internal sections have uniform transverse inballs by compactness and full-dimensionality of isotropic limits. Let \(i\) index representatives unless stated otherwise. Use the already established inputs:

- the representative projection tends to the standard \(m\)-simplex;
- every measured coordinate has low support \(\ge-O(\sqrt\delta)\), and copy coordinates within each block differ by \(O(\sqrt\delta)\);
- an actual i-high point \(p_i\) has height \(b_i=1+O(\tau)\) and every off-block representative coordinate \(O(\sqrt\delta+\tau)\), by the noisy actual-apex alignment proof;
- the outer directed estimate and high vertex error are \(O(\sqrt\delta+\tau)\);
- in each ray the scalar tangent fit has normalized density proportional to \((B_i-t)^{d-1}\) on its interval, \(B_i=1+O(\delta)\), with fixed-interior error \(O(\delta)\), and relative error \(O(\delta/r^2)\) at low positive \(r\gg\delta\).

It remains to recover the origin. If that fails at the claimed scale, pass to a sequence with
\[
h=\min_Q\sum_{\rm rep}x_i>0,\qquad h\to0,\qquad
\tau+\sqrt\delta=o(h),\quad\delta=o(h^{m+1}).
\]
This follows because a point with representative sum \(O(\tau+\delta^{1/(m+1)})\) has all physical coordinates of that order, by the low floors and copy-coordinate bounds. All sectional volumes below are in whitened Euclidean units.

## The real low-window induction

For any distinguished representative \(i\), any \(k\) other representatives designated low, and any fixed \(\theta,\rho>0\), let \(r=\theta h\). Prescribe a positive center \(w_\ell\) and an open window for each remaining representative, with \(\sum w_\ell<1\). We prove that the **good portion** of the actual section \(K_{i,r}\), consisting of points with each designated low coordinate in \((-\rho h,\rho h)\) and each remaining coordinate in its prescribed open window, has \((d-1)\)-volume at least \(c h^k\). The constants may depend on the fixed windows. It suffices to use symmetric open intervals about the centers, by narrowing arbitrary neighborhoods.

Fix \(b\in(1/2,1)\). Choose \(a>0\) small, fixed, so \(a<b\), \(a+\sum w_\ell<1\), and so a \(\lambda\)-weighted change of any bounded coordinate by an arbitrary point of \(Q\) has magnitude smaller than a quarter of any nonlow window width whenever \(\lambda\le 2a/b\). This is possible by the uniform coordinate bound. Later use \(\lambda=(a-r)/(b-r)\), so \(0<\lambda\le 2a/b\) and also \(\lambda<1/4\) for small residual. The span is bounded below for this fixed choice. We construct an actual intermediate cap \(E_a\subset K_{i,a}\) of volume \(\gtrsim h^k\) with all designated low coordinates \(\le\rho h/4\) in absolute value and nonlow coordinates within one quarter of their target window widths.

**Cap at stage \(k=0\).** By convergence of the representative projection to the standard simplex, the fixed point with representative coordinates \(a\) and \(w_\ell\) lies in the projection for all small residual. Indeed a fixed neighborhood of that point is in the interior of the limiting simplex, hence eventually in the convex projected bodies by support-function convergence. Select a point of the actual section realizing it. Mix with a sufficiently small fixed fraction of a uniform transverse inball of \(K_{i,a}\). The resulting transverse ball stays in the narrow windows and has a fixed positive volume; this is \(E_a\).

**Cap at stage \(k\ge1\).** Choose one designated low index \(j\). Use the preceding induction stage with distinguished coordinate \(j\) at \(r'=\theta' h\), the other \(k-1\) designated low indices at narrower tolerance \(\rho' h\), and the original \(i\) coordinate in a fixed small window about \(a/2\), entirely below \(a\). Other nonlow coordinates are in sufficiently narrow windows about their same centers \(w_\ell\). These source centers satisfy the required positive sum bound, since \(a/2+\sum w_\ell<1\). The source section subset has volume \(\gtrsim h^{k-1}\).

Send it along rays **toward the actual \(p_i\)** to the level \(a\). Convexity gives an image in the genuine section \(K_{i,a}\); no model discrepancy is paid. The perspective factor is
\[
\Lambda(y)=\frac{b_i-a}{b_i-x_i(y)}
\]
and is uniformly bounded away from zero, less than one, and within \(O(a)\) of one. Consequently sufficiently small \(a\) and source windows give the desired narrower nonlow coordinates under the affine combination; for low coordinates take \(\theta',\rho'\) sufficiently small, using the \(o(h)\) off-block coordinates of \(p_i\). The sectional Jacobian is
\[
\Lambda(y)^d\,
\frac{\operatorname{dist}(p_i,\{x_j=r'\})}
     {\operatorname{dist}(p_i,\{x_i=a\})}\asymp h .
\]
Indeed derivatives of a central perspective scale the determinant with the ray vector as first column by \(\Lambda^d\), and the corresponding determinant in either plane is sectional area times the apex-to-plane distance. The source plane has distance \(\asymp h\) because \(x_j(p_i)=o(h)\) and \(\theta'>0\); the target distance is bounded below. The perspective is injective since the apex is off the source plane. Its image is the required \(E_a\) with volume \(\gtrsim h^k\).

**Force the good portion at the low level.** Let \(D\) be the closed complement of the good window conditions inside \(K_{i,r}\). The Minkowski combination
\[
(1-\lambda)D+\lambda K_{i,b}
\]
lies in \(K_{i,a}\) by convexity and is disjoint from \(E_a\). If a point of \(D\) fails a low window, it cannot be below \(-\rho h\), by the uniform \(O(\sqrt\delta)=o(h)\) scalar low bound. Its failing low coordinate is therefore at least \(\rho h\); mixing in weight \(\lambda<1/4\) from \(K_{i,b}\), whose same coordinate is at least \(-O(\sqrt\delta)\), leaves that coordinate larger than \(\rho h/2\). If it fails a nonlow window, the coordinate changes by at most a quarter of the target width using the choice of \(a\), and so cannot enter the narrow intermediate cap window. Thus every Minkowski point avoids \(E_a\).

Write \(n=d-1\). If \(D\) has no positive volume the desired estimate follows from the bounded-below volume of \(K_{i,r}\). Otherwise ordinary Brunn–Minkowski for the compact measurable \(D\) and \(K_{i,b}\) gives
\[
(1-\lambda)|D|^{1/n}+\lambda |K_{i,b}|^{1/n}
\le (|K_{i,a}|-|E_a|)^{1/n}.
\]
The fitted affine section-size roots imply
\[
\left||K_{i,a}|^{1/n}-
 \big[(1-\lambda)|K_{i,r}|^{1/n}+\lambda|K_{i,b}|^{1/n}\big]\right|
 \le C\delta/h^2:
\]
use \(O(\delta)\) at fixed levels \(a,b\), \(O(\delta/r^2)\) at \(r=\theta h\), and the bounded coarea constants. All these volumes stay uniformly bounded above and below. By concavity of the root, removing \(|E_a|\) from the fixed section decreases its root by at least \(c|E_a|\). Comparing the two displays therefore gives
\[
(1-\lambda)(|K_{i,r}|^{1/n}-|D|^{1/n})
\ge c|E_a|-C\delta/h^2\gtrsim h^k.
\]
The last step uses \(\delta=o(h^{m+1})\) and \(k\le m-1\). Since the full section volume is bounded below, its difference from \(|D|\) is also \(\gtrsim h^k\), the desired good volume. This proves both the base transfer from its genuine cap and the induction step.

At \(k=m-1\), set \(\theta=\rho=1/(4m)\), leaving no nonlow windows. The good section contains a point with representative sum at most \(h/4\), contrary to the definition of \(h\). This completes the upper bound at the origin. With the already recovered high vertices and outer inclusion, convexity gives the full estimate.

## Sharpness under both budgets

The earlier fixed-high low-face truncation at depth \(t\) has residual \(\Theta(t^{m+1})\), each measured high exact, and origin gap \(\Theta(t)\). Taking \(t=c\Delta^{1/(m+1)}\) proves the first term. The earlier high-cap truncation of one representative block at depth \(t\), with a negligibly small invertible copying perturbation, has residual \(\Theta(t^d)\), high-support error \(t\), and Hausdorff gap \(\Theta(t)\), while all other measured representative highs are exact. Taking \(t=c\min\{T,\Delta^{1/d}\}\) proves the second term. These are positive-volume competitors in the same branch. The better of the unconditional and support-informed upper bounds equals the displayed envelope up to constants, and the larger of the two lower examples supplies that order. No symmetry or restriction on the number of noisy channels is imposed.
