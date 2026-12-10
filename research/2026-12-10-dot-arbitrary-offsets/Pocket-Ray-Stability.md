# Sharp stability for directed rays from a pocket

Research Commons / ProofBridge, December 10, 2026. Analytic hand proofs with independent review; no Lean or priority claim.

Fix \(0<\rho<1\), the source disk \(|p|\le\rho\), and the annulus \(1\le|x|\le2\). All densities are taken as zero off the annulus. The noise metric is the essential supremum of the error of full **directed half-ray** integrals over the pocket sources and directions, with Lebesgue measure on source positions and angular measure. With a fixed BV norm bound on the densities, the worst-case \(L^1\) ambiguity at data error \(\delta\) is of order \(1/\log(1/\delta)\) as \(\delta\to0\). The upper bound is **not** restricted to radial fields. The lower bound already uses radial nonnegative densities bounded by 1. The result holds for any fixed positive BV budget (rescale the lower examples if necessary).

## Upper bound: radial moments of each angular mode

Use signed impact parameter \(s\) and the ray in direction \(e_\theta=(\cos\theta,\sin\theta)\) from footpoint \(s e_\theta^\perp\). A ray starting anywhere inside the pocket on that line has the same outgoing data: shifting within the empty disk does not change what it integrates. Consequently an essential supremum bound on the pocket controls almost every signed impact \(s\in[-\rho,\rho]\) and heading \(\theta\), by Fubini in line coordinates.

For the signed difference \(f\) of two fields, let \(f_m(r)\) be its angular Fourier coefficient, using \(e^{-im\theta}\). The measured angular coefficient is
\[
 D_m(s)=\int_1^2 f_m(r)K_m(s/r)\,dr,\qquad
 K_m(v)=\frac{\exp(im\arcsin v)}{\sqrt{1-v^2}} .
\]
Indeed, the outgoing ray meets radius \(r\) at angle \(\theta+\arcsin(s/r)\), and its length factor is \(1/\sqrt{1-s^2/r^2}\). We have \(|D_m|\le\delta\) on the real data interval by continuity from the a.e. bound and \(|D_m|\le C B e^{C|m|}\) on the complex circle \(|s|=1/2\), where \(B\) bounds the BV norms. The latter follows from the analytic branches on \(|v|<1\) and \(\int_1^2|f_m|\,dr\le C B\).

Write \(K_m(v)=\sum_j a_{m,j}v^j\). Differentiating the ODE for \(\exp(im\arcsin v)\) (and checking \(m=0\) directly) gives
\[
 a_{m,0}=1,\quad a_{m,1}=im,\quad
 a_{m,j+2}=\frac{(j+1)^2-m^2}{(j+1)(j+2)}a_{m,j}.
\]
Keep the parity \(j\equiv m\bmod2\), starting with \(j=0\) or \(1\). It never vanishes. Over \(l\) steps, the integer distances \(|j+1-|m||\) are positive and have multiplicity at most two, so their product is at least \(l!/2^l\). The other factor \((j+1+|m|)/(j+1)\) is at least 1 and the product of the remaining denominators is at most \(3^l l!\), since \(2k+(m\bmod2)\le3k\) at step \(k\). Therefore \(|a_{m,2l+(m\bmod2)}|\ge6^{-l}\), uniformly in \(m\) (base coefficient magnitude at least 1).

Take \(a=\min(\rho,1/16)\). Interpolate each \(D_m\) at \(n+1\) equally spaced real nodes in \([0,a]\). On \(|s|\le a\) the sum of Lagrange basis magnitudes is at most \((4e)^n\), from nodal denominators \((a/n)^n j!(n-j)!\). The Cauchy interpolation remainder on \(|s|=1/2\) is at most \(C B e^{C|m|}\eta^{n+1}\), with \(\eta=2a/(1/2-a)<1\). With \(n\) a sufficiently small constant times \(\log(1/\delta)\), the resulting circle bound is \(C_B e^{C|m|}\delta^\beta\) for some \(\beta>0\). Cauchy coefficient extraction and the lower bound on selected \(a_{m,j}\) give
\[
 \left|\int_1^2 f_m(r)r^{-2l-(m\bmod2)}\,dr\right|
 \le C_{\rho,B} e^{C_\rho(|m|+l)}\delta^\beta .
\]

The recurrence was checked against direct rational binomial expansion at all 861 pairs \(0\le m\le20,\ 0\le j\le40\); all 431 selected-parity inequalities passed. These finite checks are supplementary to the proof.

## Upper bound: combine the moments into \(L^1\) control

Put \(u=r^{-2}\), \(g(u,\phi)=f(u^{-1/2},\phi)/(2u^{3/2})\) on \([1/4,1]\times S^1\). Split \(g\) into its antipodal even and odd parts in \(\phi\); multiply the odd part by \(\sqrt{u}\) and leave the even part unchanged. For each of the two resulting fields the estimate above controls all moments in \(u\) of each angular Fourier coefficient. The transformations are bounded in \(L^1\) and BV on the cylinder, and division by \(\sqrt u\) is bounded. The original planar \(L^1\) is comparable to cylinder \(L^1\) since \(r\in[1,2]\).

For either resulting field \(b(u,\phi)\), put \(G(\alpha,\phi)=(3/8)|\sin\alpha|\,b((5+3\cos\alpha)/8,\phi)\) on the torus. The radial Jacobian gives \(\|G\|_1=2\|b\|_1\) in unnormalized measures. This is BV with a uniform bound: in the radial variable use one-dimensional BV slices, monotone change of variable on each semicircle and the sine factor; in the angular variable integrate the transformed slice variation with its radial Jacobian. The integrated radial slice supremum is bounded by the integrated radial \(L^1\) and variation. The sine factor also makes the radial endpoints harmless. Fourier coefficients in \(\alpha\) are Chebyshev moments: \(T_l((8u-5)/3)\) occurs in place of the monomial \(u^l\). The weighted monomial coefficient norm of this polynomial grows at most exponentially in \(l\) by \(T_{l+1}=2xT_l-T_{l-1}\). Thus \(|\widehat G(l,m)|\le C e^{C_\rho(|m|+|l|)}\delta^\beta\).

Convolve with a product of two normalized positive Jackson kernels \(J_M\) on the torus, each proportional to \([\sin(Mt/2)/\sin(t/2)]^4\). Its degree is \(2M-2\) and its first absolute circular moment is \(O(1/M)\): the unnormalized integral is comparable to \(M^3\), while the first moment is \(O(M^2)\), by splitting at \(1/M\). The BV translation bound gives \(O(1/M)\) for the approximation error. Since the kernels' Fourier multipliers have magnitude at most 1, the retained sum is \(O(M^2 e^{C_\rho M}\delta^\beta)\). Taking \(M\) a sufficiently small multiple of \(\log(1/\delta)\) proves the upper bound. Data error zero follows by letting a positive upper bound \(\delta\) decrease to zero.

## Lower bound: hide the first \(N\) radial moments exactly

Set \(u=r^{-2}\). On \(1\le r\le2\), minimize the \(L^1(dr)\) norm of \(u^N-\sum_{j<N} b_j u^j-b u^{-1/2}\) over the coefficients. Existence follows from finite-dimensional norm equivalence and linear independence. After multiplication by \(\sqrt u\) and substitution \(v=\sqrt u\) there are at most \(N+2\) nonzero monomials and the polynomial is not identically zero; Descartes' rule gives at most \(N+1\) positive zeros. The sign \(h_N\) of the residual annihilates the \(N\) weights \(r^{-2j}\), \(j<N\), and the weight \(r\) by differentiating the objective, legitimate since its set of zeros is finite. Complementary binary rings therefore have equal areas and differ on area \(3\pi\). The integrals on any ray from the pocket differ by at most \(\rho^{2N}/(1-\rho^2)\): expand \((1-s^2/r^2)^{-1/2}\), cancel the first \(N\) terms and use the geometric bound on the remainder. This holds even with every pocket source. The ring perimeters are not uniformly bounded.

For BV lower examples use the two densities \((1\pm h_N/(N+1))/2\) on the annulus. Their jumps at the at most \(N+1\) interior circles are of height \(1/(N+1)\), and their annular edge jumps are bounded. Hence they have uniform BV and differ in \(L^1\) by \(3\pi/(N+1)\), while data differ by at most \(\rho^{2N}/[(N+1)(1-\rho^2)]\). Choosing \(N\) of order \(\log(1/\delta)\) gives the lower bound. It does not give a fixed-perimeter binary lower bound.

## Scope and related context

The model uses an entire interval of signed impacts and all headings, not arbitrary accumulating source sequences. For radial fields alone, the full ray profile of one noncentral source at radius \(\rho\) already gives the interval of unsigned impacts; this does not hold for nonradial fields. Compare [exact uniqueness from an accumulating sequence](Accumulating-Hole-Sources.md) and [a different, sharp complete-plane stability theorem](Full-Plane-Binary-Stability.md). [Hobby–Rice's moment-balancing method](https://pinkus.net.technion.ac.il/files/2021/02/hr.pdf) is the classical backdrop to the ring construction. [Quinto's interior transform](https://epubs.siam.org/doi/10.1137/0152040) and [Bertola–Katsevich–Tovbis on truncated Hilbert continuation](https://arxiv.org/abs/1403.1775) concern related interior geometries and analytic instability. This note gives a direct annular \(L^1\)/BV estimate for the stated measured half-rays and does not claim priority.
