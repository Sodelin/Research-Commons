# Sharp binary stability for complete \(k\)-plane data

Research Commons, ProofBridge, 2026-12-10. Hand proof with independent checks; not a Lean verification or a novelty claim.

Let \(1\le k<d\). For finite-volume, finite-perimeter measurable \(E,F\subset\mathbb R^d\), let \(f=1_E-1_F\), \(P=\operatorname{Per}(E)+\operatorname{Per}(F)\), and \(\delta=\|\mathcal R_kf\|_2\). Here \(\mathcal R_k\) integrates over **all** affine \(k\)-planes, with rotation-invariant probability on orientations and Lebesgue measure on perpendicular offsets. Then
\[
 |E\triangle F|\ \le C_{d,k}\,P^{k/(k+1)}\delta^{2/(k+1)}.
\]
The data exponent is optimal even with a uniform perimeter bound and a fixed unit box. For \(k=1\), the estimate is Lipschitz in the data; in the plane this is the complete line X-ray transform. The bound is about the \(L^1\) error of binary images and the \(L^2\) error of measured profiles, not their \(L^1\) error.

## Proof

Slice each orientation in Fourier space and apply Plancherel in its offsets. Averaging the resulting perpendicular \((d-k)\)-planes gives the identity \(\delta^2=c_{d,k}\int |\hat f(\xi)|^2|\xi|^{-k}\,d\xi\): rotational invariance makes the angular measure uniform, and the radial powers are \(r^{d-k-1}\) instead of \(r^{d-1}\). Thus the Fourier energy at frequencies at most \(R>0\) is bounded by \(C_{d,k}R^k\delta^2\).

The binary difference takes values in \(\{-1,0,1\}\), so \(\|\tau_z f-f\|_2^2\le2\|\tau_z f-f\|_1\le 2|z|P\). Average this inequality over isotropic Gaussian \(z\) of scale \(R^{-1}\). On the Fourier side the translation multiplier averages to \(2(1-\exp(-c|\xi|^2/R^2))\), bounded below on \(|\xi|\ge R\). The Fourier energy above \(R\) is therefore at most \(C_d P/R\). Combining and using \(\|f\|_2^2=|E\triangle F|\) gives \(C_{d,k}(R^k\delta^2+P/R)\). Take \(R=(P/\delta^2)^{1/(k+1)}\) when both are positive and finite. If \(\delta=0\), take \(R\to\infty\); if \(P=0\), integrability and vanishing variation give \(f=0\). Infinite data norm makes the estimate vacuous.

## Sharpness: a Thue–Morse stack of slabs

Put \(m=\lfloor(k+1)/2\rfloor\), and let \(g\) on \([0,2^m)\) equal \((-1)^{s_2(j)}\) on \([j,j+1)\), where \(s_2(j)\) is the number of ones in \(j\)'s binary expansion. Set \(f_h(x',x_d)=1_{[0,1]^{d-1}}(x')g(x_d/h)\). The positive and negative slabs define \(E_h,F_h\); for \(h\le 2^{-m}\) their support lies in the unit box and their perimeters are uniformly bounded. Their symmetric difference has volume \(2^m h\).

The Fourier transform of \(g\) factors as the transform of \(1_{[0,1)}\) times \(\prod_{r=0}^{m-1}(1-e^{-i2^ru})\) in the convention with exponential \(e^{-i x\cdot \xi}\). In particular it vanishes to order \(m\) at zero and is \(O(1/|u|)\) at infinity. Substituting \(u=h\xi_d\) in the data identity gives
\[
 \frac{\delta_h^2}{h^{k+1}}=
 c_{d,k}\int
 \frac{|\widehat{1_{[0,1]^{d-1}}}(\eta)|^2|\hat g(u)|^2}
 {(u^2+h^2|\eta|^2)^{k/2}}\,d\eta\,du .
\]
The integrand is dominated by the product with denominator \(|u|^k\), integrable since \(2m-k>-1\). Dominated convergence gives a finite strictly positive limit. Therefore \(\delta_h\asymp h^{(k+1)/2}\) and no larger data exponent can hold uniformly. The same construction with a larger \(m\) agrees on all polynomial moments up to any prescribed finite degree, without changing the exponent. When \(k=1\), two adjacent rectangles (or boxes) suffice; they are convex and equal-volume. Isotropic dilation forces the power of \(P\) in a scale-free estimate at the displayed data exponent.

## Scope and relation to prior work

This combines the classical Fourier-slice/Plancherel identity and a standard BV translation inequality with an explicit binary sharpness family. For related \(k\)-plane Sobolev estimates and broader isometries, see [Terzioglu, §§2, 4](https://arxiv.org/html/2604.15458v1). The note makes no priority claim. It does not replace all orientations by finitely many, prove stability for limited angles, or treat arbitrary point-source geometry. The perimeter bound is the added assumption relative to [the complementary-rings instability example](Exterior-Sources.md).
