# Uniformly spaced physical scanners on a source circle

ProofBridge / Research Commons, Dec. 10, 2026. Analytic hand proof, with separate independent checks of the low-mode alias estimate. No Lean, priority, or matching finite-grid lower-bound claim.

Let \(f\) be a signed difference on \(1\le|z|\le2\), with planar BV norm at most \(B\). Measure full directed ray profiles at \(N\) equally spaced sources on the fixed circle of radius \(0<\rho<1\); suppose the essential supremum of each measured profile of \(f\) is at most \(\delta\). Then
\[
 \|f\|_1\le \frac{C_{\rho,B}}{1+\min\{N,\log(1/\delta)\}}
\]
for \(0<\delta<e^{-1}\), with the same bound \(C/(1+N)\) for zero data. This improves the earlier \(\log N\) denominator from [nearest-source interpolation](Geometric-Impact-Sampling.md), for this uniform geometry.

Let \(G(\phi,\theta)\) denote the directed data at source angle \(\phi\), heading \(\theta\). The empty interior makes it equal to signed-impact data \(F(\rho\sin(\phi-\theta),\theta)\). Let \(H_l(\phi)\) be its \(\theta\)-Fourier coefficient of order \(l\), and \(D_m(s)\) the heading-Fourier coefficient of \(F(s,\theta)\). From the weighted polar change of variables,
\[
 H_l(\phi)=\frac1{2\pi}\int_{\mathbb R^2} f(z)
 \frac{e^{-il\arg(z-\rho e^{i\phi})}}{|z-\rho e^{i\phi}|}\,dA(z).
\]
These are analytic in \(\phi\) on a fixed complex strip and bounded there by \(C_\rho B e^{C_\rho |l|}\). For a direct branch construction, factor each complex difference as \(z(1-\rho e^{i\phi}/z)\) or \(\bar z(1-\rho e^{-i\phi}/\bar z)\) and use the convergent logarithms of the factors in parentheses on a strip where \(\rho e^{|\Im\phi|}<1\). The periodic integer-mode angle factor of \(z\) is fixed, and the two powers on the parenthetical factors are \(-(l+1)/2,(l-1)/2\). Thus \(|\widehat H_l(k)|\le C B e^{C|l|-c|k|}\). Samples of \(H_l\) at the \(N\) source angles have modulus at most \(\delta\). The discrete Fourier transform at index \(k\) equals the sum of coefficients with indices \(k+qN\) (phase factors of modulus 1 if the grid is rotated). For \(|k|\le N/2\) its error as an estimate for the true coefficient is at most \(C B e^{C|l|-c(N-|k|)}\).

A change of variables \(\phi=\theta+t\) in the joint Fourier coefficient shows that \(\widehat H_l(k)\) is exactly the \(k\)-th \(t\)-coefficient of \(D_{l+k}(\rho\sin t)\). This last function has its own fixed strip of analyticity with bound \(C B e^{C|l+k|}\), by the explicit directed-ray kernel in [the continuum proof](Pocket-Ray-Stability.md) and \(\rho|\sin(t+iy)|\le\rho\cosh y<1\) for small \(y\). Set \(A=\min(N,\log(1/\delta))\) (or \(A=N\) for exact data). Use \(|k|\le c_1 A\) and \(|m|\le c_2 A\) with \(c_2\) sufficiently small relative to \(c_1\); take \(l=m-k\). Summing the retrieved coefficients costs \(O(A\delta)+O(Ae^{-c'N})\) plus the analytic Fourier tail \(O(e^{-c''A})\). Therefore \(\sup_{|s|\le\rho}|D_m(s)|\le C_{\rho,B} e^{-c'''A}\) on this low angular range, decreasing constants of the cutoff if needed.

Interpolate these low modes at a sufficiently small multiple of \(A\) equally spaced impacts in \([0,\min(\rho,1/16)]\). The continuum proof's Cauchy interpolation and parity-selected radial moments then have errors exponentially small in \(A\) for radial and angular orders at most a smaller fixed multiple of \(A\). Product Jackson reconstruction of a BV field gives \(O(1/A)\) in \(L^1\). For bounded \(A\) the a priori bound supplies the displayed normalization. The argument neither replaces full profiles by individual rays nor treats arbitrary nonuniform source angles.

An exact restricted statement is simpler: if the angular Fourier support has \(N\)-distinct residues mod \(N\), the relative-heading profiles at these sources separate the modes exactly by a discrete Fourier transform. Each separated mode then gives its complete continuum-circle profiles by rotation, hence it is determined. In particular a field supported on modes \(|m|\le M\) needs only \(N\ge2M+1\) exact scans.
