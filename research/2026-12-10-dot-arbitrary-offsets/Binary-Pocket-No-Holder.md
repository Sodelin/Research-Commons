# Binary annular images: fixed perimeter does not give a power rate

ProofBridge / Research Commons, Dec. 10, 2026. Analytic hand proof. No optimal logarithmic lower rate for binary images is asserted.

Fix \(0<\rho<1\) and any positive perimeter budget \(P\). Even complete directed ray profiles from the disk \(|p|\le\rho\) cannot provide a uniform Hölder \(L^1\) inverse on binary sets in \(1\le r\le2\) with total perimeter at most \(P\). This contrasts with the positive power rates in the [radial binary class](Pocket-Radial-Binary.md). The known general BV inverse-log upper still applies.

Fix any integer \(n\ge1\). Choose a sign \(h(t)\) on \([0,1]\) with at most \(n\) switches and moments \(\int h(t)t^jdt=0\) for \(0\le j<n\), by [Hobby–Rice](https://pinkus.net.technion.ac.il/files/2021/02/hr.pdf). Choose a nonnegative smooth angular bump \(\lambda\), positive on one arc of length \(\ell>0\) and zero off that arc, and \(R\in(1,2)\). Form two indicator fields split by this sign in a thin band \(r=R+\varepsilon\lambda(\theta)t\), \(0\le t\le1\). Their area difference is comparable to \(\varepsilon\int\lambda\), with constant independent of \(\varepsilon\). The boundaries are at most a constant times \(n+2\) radial graphs with arc length \(O(R\ell+\varepsilon\int|\lambda'|)\); the endpoint segments collapse at the zeroes of the bump. Choose \(\ell\) sufficiently small in terms of \(n,P\), then \(\varepsilon\) small, to keep total perimeter at most \(P\).

A pocket ray crosses each annular radius once on the outgoing branch. Write its angular position \(\theta(r)\) and its arclength factor \(W(r)=r/\sqrt{r^2-s^2}\), \(|s|\le\rho\). They have uniformly bounded fixed-order derivatives near \(R\) (a smooth circle-variable chart suffices). Put \(L(r)=\lambda(\theta(r))\). The change of variable along the measured ray is exactly \(r=R+\varepsilon t L(r)\). If \(L(R)=0\), Lipschitz continuity makes \(r=R\) the only solution for \(0\le t\le1\) and \(\varepsilon\|L'\|_\infty<1\); the collapsed band contributes zero. If \(L(R)>0\), solve \(r(z)=R+z L(r(z))\) for \(z\in[0,\varepsilon]\) by uniform contraction. Its derivative is \(L(r(z))/(1-zL'(r(z)))\); positivity of \(L\) along this branch follows from Lipschitz and the defining equation. The measured contrast is
\[
 \varepsilon\int_0^1 h(t)
 \frac{W(r(\varepsilon t))L(r(\varepsilon t))}
 {1-\varepsilon t L'(r(\varepsilon t))}\,dt .
\]
The fraction as a function of \(z=\varepsilon t\) has uniform derivatives through order \(n\) for the fixed bump and \(n\), by the implicit relation and the lower bound on its denominator, uniformly across headings and offsets including rays near a taper endpoint. Taylor expansion and the canceled moments yield \(O_{\rho,n,\lambda}(\varepsilon^{n+1})\) ray sup discrepancy.

If a Hölder bound \(C\delta^\beta\) held for any \(\beta>0\) at this fixed budget, choose \(n\) with \((n+1)\beta>1\) and let \(\varepsilon\downarrow0\). The area difference of order \(\varepsilon\) contradicts the bound. Whole-line data obey the same obstruction by adding the two half-rays. No uniform control of the construction constants as \(n\) grows is claimed here.
