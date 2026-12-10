# Sharp low-vertex recovery needs no high-support data

On a proper or full calibrated simplex block branch with \(2\le m\le d\), the all-low reference vertex alone obeys
\[
\operatorname{dist}(0,Q)\lesssim \delta^{1/(m+1)}
\]
for arbitrary convex competitors, **without any high-support information**, vertex cap, volume floor, or angular restriction. The exponent is sharp by the known low-face cuts with exact highs. This refines the previous full-Hausdorff cap-free alternatives: for a proper branch the slower unconditional \(1/d\) full rate can come from high/outer geometry, but not from the all-low vertex.

The proof is a refinement of the actual-cap/bad-section induction in the all-noisy theorem. The earlier proof assumed off-block heights of the chosen actual apex are \(o(h)\) at the candidate low scale \(h\). Here no such assumption is needed. Constrain the source i-band proportionally to \(h/(h+M)\), where \(M\) is the largest relevant off-block apex height, and orient the perspective from the low coordinate attaining \(M\). Its enlarged sectional Jacobian exactly compensates the lost band volume.

## Setup and known inputs

Fix one representative per block, work in whitened coordinates, and retain the original calibrated affine function \(x_i\) for each representative. The measured gradient norms are bounded above and away from zero, the bodies are uniformly bounded and have a uniform positive inball, and fixed internal sections have uniform transverse inballs. The representative projection tends to the standard \(m\)-simplex by block localization. Every representative coordinate has low support at least \(-O(\sqrt\delta)\), and same-block coordinate differences are \(O(\sqrt\delta)\). An arbitrary actual high point \(p_i\in Q\) has \(b_i=x_i(p_i)\to1\) by the scalar endpoint fit; we will not need any rate for this or for its off-block coordinates.

If the claim fails, the low floors and copy thickness yield a sequence with
\[
h=\min_Q\sum_{\rm rep}x_i>0,\qquad h\to0,\qquad
\delta=o(h^{m+1}),\quad \sqrt\delta=o(h).
\]
The scalar tangent fit gives actual sectional size roots within \(O(\delta)\) of a common affine root at fixed interior levels (uniform on compact bands), and within \(O(\delta/h^2)\) at a low positive level \(r=\theta h\) with fixed \(\theta>0\). All these root volumes stay bounded and bounded below.

Use exactly the same induction as in the all-noisy theorem: for a distinguished representative \(i\), \(k\) extra low representatives in a set \(L\), positive fixed \(\theta,\rho\), and open windows about a prescribed positive vector \(w\) on the remaining representatives with sum less than one, show volume \(\gtrsim h^k\) in the actual \(K_{i,\theta h}\) with \(|x_\ell|<\rho h\) for \(\ell\in L\) and the nonlow coordinates inside their windows. The base genuine cap and the transfer from a genuine cap to the low level are unchanged. Only the genuine cap construction in the induction step needs modification.

## Adaptive source-band lemma

Suppose the induction statement holds for \(k-1\), with \(k\ge1\), and fix the desired stage \(i,L,w,\rho\). Let
\[
M=\max_{j\in L}|x_j(p_i)|
\]
and choose a low source index \(j\in L\) attaining it. Pick two distinct sufficiently small positive constants \(\theta_1,\theta_2<\rho/16\). For every real number \(z\),
\[
\max(|\theta_1h-z|,\ |\theta_2h-z|)\ \ge c(h+|z|).
\]
Indeed the two separated values give a lower bound \(c h\) when \(|z|=O(h)\), and either works when \(|z|\) is large relative to \(h\). Use one of \(r'=\theta_1 h,\theta_2 h\) for the source height \(x_j=r'\) with \(z=x_j(p_i)\). The induction hypothesis is available with both fixed height multipliers and any finite choice of source representative, so its constants can be made uniform over these choices.

Apply the prior stage at that height, taking \(L\setminus\{j\}\) at a sufficiently narrow tolerance \(\rho' h\), the original target coordinate \(x_i\) in a fixed small interval around a positive \(a_0\), and the remaining coordinates in narrower windows about \(w\). Choose \(a_0\) small enough that these positive centers sum to less than one and that every possible subsequent comparison level \(a\le 3a_0\) is small compared with the fixed nonlow window widths. The source portion of \(K_{j,r'}\) has volume \(\gtrsim h^{k-1}\).

Set
\[
\omega=c_*\frac{h}{h+M}
\]
with a fixed \(c_*>0\) small compared with the fixed i-band width and the low/nonlow tolerances. Partition that fixed source i-band into \(O(1/\omega)\) subintervals of length at most \(\omega\). One bin contains source volume \(\gtrsim \omega h^{k-1}\). Choose a comparison height \(a\) just above its upper endpoint, at an additional separation at most \(\omega\). Then \(a\) lies in a fixed compact positive interval (it can vary with the body), and for all retained source points \(0<a-x_i(y)\le 2\omega\).

Send that source subset toward the **actual** \(p_i\) to the level \(a\). The image lies in the true section \(K_{i,a}\) by convexity. Its perspective factor \(\Lambda=(b_i-a)/(b_i-x_i(y))\) is bounded away from zero and at most one, and \(1-\Lambda=O(\omega)\). For every \(\ell\in L\), the contribution from \(p_i\) is therefore at most
\[
C\omega\,|x_\ell(p_i)|\le C c_* h.
\]
Choose the fixed constants to leave all those coordinates within \(\rho h/4\). Since all coordinates of \(p_i\) stay bounded, the nonlow moves are \(O(\omega)\) in addition to the chosen narrow source widths, so remain within one quarter of the target windows.

The central perspective Jacobian is \(\Lambda^d\) times the ratio of apex-to-plane distances. The source distance is now \(\gtrsim h+M\), by choosing \(j,r'\) exactly as above; the target distance is fixed-order. The map is injective on the source plane. Thus the genuine intermediate cap \(E_a\) produced this way has volume
\[
|E_a|\gtrsim (h+M)\,\omega h^{k-1}\asymp h^k.
\]
This is the full volume required in the induction, regardless of the sizes or alignment errors of the high supports.

## Finish with the real bad-part Brunn–Minkowski inequality

For clarity, the rest of the induction is recalled. At \(k=0\) a genuine cap \(E_a\) of fixed positive volume in the narrow nonlow windows is obtained from an actual point with those representative coordinates in \(K_{i,a}\) and a small fraction of its uniform transverse inball, by interiority in the limiting simplex projection. For every stage choose fixed \(b>1/2\) below the actual high for small residual and \(\lambda=(a-r)/(b-r)\), with \(r=\theta h\). All possible \(a\)'s above lie in a fixed positive compact subinterval, small enough that \(\lambda<1/4\) and its effect on any bounded nonlow coordinate is less than a quarter window width.

Let \(D\) be the compact bad part of \(K_{i,r}\), the complement of the prescribed open windows inside that section. Convexity puts \((1-\lambda)D+\lambda K_{i,b}\) in \(K_{i,a}\). This set misses \(E_a\): a low violation is necessarily positive by the scalar lower floor \(o(h)\), and mixing against the same floor at \(b\) keeps it larger than the cap tolerances; a nonlow violation is preserved by the small coefficient \(\lambda\). Thus with \(n=d-1\) ordinary Brunn–Minkowski gives
\[
(1-\lambda)|D|^{1/n}+\lambda |K_{i,b}|^{1/n}
\le (|K_{i,a}|-|E_a|)^{1/n}.
\]
If \(D\) is null the good volume is immediate. In the positive case subtract the fitted affine section-root relation for the *full* low section. Its error is \(O(\delta/h^2)=o(h^k)\) for \(k\le m-1\), while taking out \(E_a\) decreases the bounded comparison root by \(\gtrsim |E_a|\). Hence
\[
|K_{i,r}|^{1/n}-|D|^{1/n}\gtrsim h^k.
\]
The full volume is bounded below, so the good section volume is \(\gtrsim h^k\). This completes the induction for all fixed windows. At \(k=m-1\) take \(\theta=\rho=1/(4m)\); the constructed real point has representative sum at most \(h/4\), a contradiction.

The matching low-corner examples are the all-low-face clipping of the usual simplex, exact-high common rescaling, and arbitrarily small rank-filling copying for proper branches. They have origin distance of order \(t\) with residual \(\Theta(t^{m+1})\). For \(m=d\) the same all-low cut in the full reference gives degree \(d+1\). No high-support measurement is used in this upper or needed to attain the obstruction.
