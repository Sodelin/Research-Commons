# Precise stationary bracket on the upper interior branch

For deletion \(j=1\) of the ordered angular quintic roots on the sorted singular shape arc, the derivative of \(\log R_1(\tau)\) is strictly positive at
\(\tau=0.00736170\) and strictly negative at \(\tau=0.00736173\), where \(\tau=a-b\).
Thus there exists a stationary point in that open interval. This provides an exact derivative bracket, not by itself a proof of global maximizing uniqueness.

The proof uses the exact \(\sigma(\tau)=a+b\) bisection bracket from the one-dimensional parameterization and derives \(z_i'\) of the retained angular roots from the quintic and invariant determinant equations. Every root and derivative calculation is enclosed by exact rational arithmetic; only the display of final decimals is floating. At the parameter midpoint \(m=0.007361715\), it bounds \(R_1(m)\) and the magnitude of \((\log R_1)'(m)\) in the same way. **Conditional on concavity of \(\log R_1\) on the bracket**, the stationary value \(R_{\max}\) satisfies
\[
 R_1(m)\le R_{\max}\le
 R_1(m)\exp\!\big(\delta |(\log R_1)'(m)|\big)
 \le \frac{R_1(m)}{1-\delta |(\log R_1)'(m)|},
 \qquad \delta=(0.00736173-0.00736170)/2.
\]
The last inequality is valid because the nonnegative exponent is less than 1, as checked exactly. The precise replay certifies the conservative rational enclosure
\[
 2.63932159726<R_{\max}<2.63932159728,
\]
with tighter enclosure displayed approximately \([2.639321597267821,2.639321597271676]\). Before applying the conditional upper bound globally, use the separate global branch separation and concavity certificate if it has passed; the unconditional interior witness already gives a strict lower bound for \(H_*\).

**Replay:** Python 3 + SymPy; exact operations apply throughout all tests, floating used only for final decimal display. Executed: PASS stationary bracket and conditional concave maximum enclosure.
