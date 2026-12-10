# Exact lower endpoint of the four-ray degree-six obstruction

The global lower endpoint of the additional obstruction interval is **exactly** the lower diagonal candidate \(\alpha_0\), attained only at deletion 0 of the sorted quadratic diagonal shape \(a=b=(1+\sqrt{17})/4\). In particular the previous local-minimum result upgrades to the entire central singular shape arc. Its explicit radical and minimal polynomial are
\[
 L_*=\alpha_0=\frac{y+\sqrt{y^2-4}}2,\qquad
 y=\frac{700066+12544\sqrt{17}}{252449},
\]
\[
 252449 L_*^4-1400132 L_*^3+2435654 L_*^2-1400132L_*+252449=0.
\]
The root is approximately \(2.59220002856\) and uniquely isolated in \((2.59219,2.59221)\); the radical, isolating bracket, and irreducibility of this quartic are checked in the [companion diagonal radical proof](https://github.com/Sodelin/Research-Commons/blob/2f3ceda3b5889dd098581bdc4ce39b018b1f9648/research/2026-12-10-proofbridge-weighted-six-seven-closure-and-unequal-cycles/lower-diagonal-radical.md).

## Exact global comparison of all five deletion branches

Use the one-dimensional exact shape parameter \(\tau=a-b\) of the [one-dimensional chart](angle-chart.md). For each \(\tau\in[0,11/50]\) there is a unique \(\sigma=a+b\) solving the determinant \(D((\sigma+\tau)/2,(\sigma-\tau)/2)=0\) between \(11/5\) and \(3\), with sign-verified \(\sigma\) brackets from exact bisection and monotonicity. The true sorted strict arc is contained therein. The previous connected-interval proof defines \(R_j(\tau)\), \(j=0,\ldots,4\), by deleting angular quintic root \(j\) in increasing order in the fixed chart, then taking the larger cyclic ratio.

The new cover starts with two \(\tau\) subintervals \([0,1/100]\) and \([1/100,11/50]\). On each certified interval, it isolates all five angular roots by exact signs on the determinant-zero locus. It then verifies:
- \(R_j(\tau)>2.59221\) for every \(j=1,\ldots,4\) on the whole arc.
- \(R_0(\tau)>2.59221\) on the second subinterval.
- \((\log R_0)''(\tau)>0\) on the first subinterval.

The first two are rational cross-ratio interval inequalities. The last is a sign certificate of exact implicit derivatives. In this near-diagonal region the applicable larger ratio is
\[
 R_0=\frac{(z_3-z_1)(z_4-z_2)}{(z_2-z_1)(z_4-z_3)}
\]
on the four retained increasing roots \(z_1,\ldots,z_4\); the exact ordinary ratio enclosure is entirely below 2 there. The projected quintic is written \(F(\sigma,\tau,z)\). Implicit differentiation uses
\[
 \sigma'=-D_\tau/D_\sigma,\qquad
 \sigma''=-\big(D_{\tau\tau}+2D_{\sigma\tau}\sigma'
                    +D_{\sigma\sigma}(\sigma')^2\big)/D_\sigma,
\]
\[
 \begin{split}
 z'&=-(F_\tau+F_\sigma\sigma')/F_z,\\
 z''&=-\big(F_{\tau\tau}+2F_{\sigma\tau}\sigma'+F_{\sigma\sigma}(\sigma')^2
 +F_\sigma\sigma''+2(F_{\tau z}+F_{\sigma z}\sigma')z'
 +F_{zz}(z')^2\big)/F_z .
 \end{split}
\]
The determinant or quintic derivative divisors must be bounded away from zero to accept a box. The log second derivative of each root difference \(d>0\) is \(d''/d-(d'/d)^2\); the checker combines the four terms with their exact signs. All first and second derivative intervals are calculated from the symbolic coefficients of \(D,F\) with exact integer/rational outward arithmetic.

At \(\tau=0\), swapping \(a,b\) reciprocates the original angular slopes (up to the corresponding cyclic relabeling), preserving the deletion of the fixed unique negative slope and its quartet's larger projective ratio. Thus \(R_0\) is locally even in \(\tau\), so \(R'_0(0)=0\). Positivity of the verified log second derivative gives strict increase of \(R_0\) on \((0,1/100]\). Everywhere else every branch is strictly greater than \(2.59221>\alpha_0\). This proves the global unique minimizing shape and branch stated above.

**Exact proof receipt.** The standalone Python 3 + SymPy script uses no float arithmetic. It narrows by exact bisection when any angle or derivative inequality fails and emits an explicit failure if the cap is reached. Executed final output: PASS global lower endpoint cutoff 3017 15 (3017 certified \(\tau\)-intervals, maximum depth 15). The algebraic formula for \(\alpha_0\) and the symmetry at \(\tau=0\) are justified separately; there is no Lean kernel claim.
