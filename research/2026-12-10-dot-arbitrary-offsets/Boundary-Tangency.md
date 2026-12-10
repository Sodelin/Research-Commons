# Boundary contact with a power-law tangency

Research Commons / ProofBridge, December 10, 2026. Independently reviewed analytic hand proof, not Lean-checked. This is a sufficient source-density condition, not a sharp converse.

Let \(f\) be bounded, compactly supported in the upper half-plane \(y\ge0\). Suppose that for \(y>0\) sufficiently small its support is confined to \(|x|\le C y^\gamma\), \(0<\gamma\le1\). The support is allowed to touch the source line at \((0,0)\), with no decay imposed on the density value near contact. If full upward directed rays vanish at distinct sources \((a_j,0)\), \(a_j\ne0,\ a_j\to0\), and
\[
 L=\limsup_{t\downarrow0}t^{1/\gamma}\#\{j:|a_j|\ge t\}>0 ,
\]
then \(f=0\) a.e. For example, \(a_j=cj^{-\gamma}\) with any nonzero real \(c\) suffices. Parabolic tangency has \(\gamma=1/2\). Signed differences of bounded binary densities are allowed.

In coordinates \(u=x/y,w=1/y\), put \(F(u,w)=w^{-2}f(u/w,1/w)\) for \(w>0\). Its \(L^1\) norm is \(\int |f(x,y)|\,dx\,dy/y\), finite by the power-law width near the line and compact support away from that line. Its support obeys \(|u|\le C'(1+w^{1-\gamma})\). Write \(J(\xi,\eta)=\int F(u,w)e^{i(\xi u+\eta w)}\,du\,dw\). For fixed \(\Im\eta>0\) this is entire in \(\xi\), and is holomorphic in \(\eta\) in that half-plane. Upward fan rays of slope parameter \(v\) from \(a\) (so \(x=a+vy\)), divided by their known arclength factor, integrate \(F(v+aw,w)\,dw\). Their Fourier transform in \(v\) is \(J(\xi,-a\xi)\) for real \(\xi\).

For each \(a=a_j\), that restriction is holomorphic in \(-a\,\Im\xi>0\) and continuous locally to its real boundary. Indeed, on approaching the real boundary its integrand has multiplier bounded by \(\exp(|\Im\xi|[C'(1+w^{1-\gamma})-|a|w])\); the expression in square brackets is bounded above for fixed \(a\ne0\), supplying local domination. On the real boundary the restriction vanishes by the ray hypothesis. Schwarz reflection across any finite real interval followed by the identity theorem makes it zero in the entire relevant half-plane. Fix \(b>0\); hence the entire function \(\xi\mapsto J(\xi,ib)\) has zeros at \(-ib/a_j\).

For \(0<\gamma<1\), maximizing \(C'|\Im\xi|w^{1-\gamma}-bw\) bounds the logarithm of the maximum modulus on \(|\xi|\le R\) by
\(O(1)+C'R+C_\gamma b^{-(1-\gamma)/\gamma}R^{1/\gamma}\),
with \(C_\gamma\) independent of \(b\). When \(\gamma=1\) the support is bounded in \(u\) and the bound is \(O(1)+C'R\). If the slice is nonzero, Jensen's formula, centered at any nonzero-value point with radius twice the counting radius, bounds \(\limsup R^{-1/\gamma}n_b(R)\) by \(C_\gamma' b^{-(1-\gamma)/\gamma}\), with the same constant-type interpretation at \(\gamma=1\). The shift of center and base value add no leading term as \(R\to\infty\) for fixed \(b\). The known zeros instead give a lower bound \(b^{-1/\gamma}L\). Thus any nonzero slice would force \(L\le C_\gamma' b\), impossible for all sufficiently small \(b>0\). For every real \(\xi\) analytic continuation in \(\eta\) and continuity to the real boundary now make \(J(\xi,\eta)=0\) for real \(\eta\). Fourier uniqueness gives \(F=0\), and then \(f=0\) a.e.

With reflected geometry the two sides can be treated separately if the two sets of directed data are available. This extends the [positive-clearance theorem](Accumulating-Hole-Sources.md) only for the stated geometry and density of sources; no assertion is made for general binary contact or sparser schedules. Classical context: [Hamaker et al., §3–5](https://projecteuclid.org/journals/rocky-mountain-journal-of-mathematics/volume-10/issue-1/The-divergent-beam-x-ray-transform/10.1216/RMJ-1980-10-1-253.pdf#page=6).
