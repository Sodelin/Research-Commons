# One-dimensional exact cover and tighter central angle envelope

The additional angle obstruction interval of the complete strict-central four-ray stability classification lies strictly inside **\((2.592,2.6394)\)**. In particular, degree six is sufficient uniformly as a worst-reference local order with unrestricted nearby strict hexagons for larger cyclic ratio in \((2,2.592]\) or \([2.6394,\infty)\setminus\{3,4\}\). This strengthens the earlier \((2.59,2.64)\) certified envelope. With the known endpoint witnesses it gives
\[
 2.592<L_*\le \alpha_0\simeq2.59220002856,
 \qquad 2.6393215933<H_*<2.6394.
\]
It does not identify either exact endpoint.

## Exact one-dimensional sorted-shape chart

Put \(\sigma=a+b\), \(\tau=a-b\) in the sorted positive-turn odd-singular chart \(D(a,b)=0\). The earlier complete arc theorem shows it is parameterized by the normalized corner product \(w\in[w_0,w_1]\), where \(w_1<347757/10^7\). The sorted largest normalized turn \(p\) is the largest root of \(x^3-x^2+s_2 x-w\), with \(s_2=(45w+2w^2)/(5-6w)\). The latter is increasing in this range and \(s_2<21/64\), so the cubic's derivative at \(3/8\) is negative; its largest root \(p\) is therefore greater than \(3/8\). Since \(p=(\sigma-1)/(\sigma+1)\), one gets \(\sigma>11/5\). The earlier reciprocal-sum bound gives \(p<1/2\), hence \(\sigma<3\).

Expand the exact primitive invariant as \(D((\sigma+\tau)/2,(\sigma-\tau)/2)\). The replay verifies its derivative in \(\sigma\) is positive throughout \(\sigma\ge11/5, 0\le\tau<1\), and its derivative in \(\tau\) is positive for \(\tau>0\) there. It does so by extracting the coefficients in \(\tau^2\), using \(0\le \tau^2\le1\) for the negative highest-degree coefficient, and expanding the resulting univariate lower bounds in \(\sigma-11/5\), where all retained coefficients are positive. Thus at most one \(\sigma\) solves the equation for each \(\tau\), and the continuous sorted arc is injectively parameterized by \(\tau\). Its two endpoint values are \(0\) and \(1/c_1-1<11/50\) by the exact diagonal endpoint isolation. For all \(\tau\in[0,11/50]\), even slightly beyond that last endpoint, the \(\sigma\) root has opposite bracket signs at \(11/5\) and \(3\), again verified exactly.

In every rational \(\tau\)-interval, bracket \(\sigma\) by exact bisection on the two endpoint values of \(\tau\), using the two monotonicity properties. This produces a single \((\sigma,\tau)\) box with no two-dimensional shape search. All cofactor quintic coefficients are transformed to shifted variables \((\sigma-5/2,\tau)\); no approximation to the shape curve is involved in the proof.

## Exact angular bound

As in the previous envelope, angular quintic root bracket signs can be checked conditionally on \(D=0\) by subtracting a rational trial multiple of \(D\) before shape interval arithmetic. The endpoint extrema of a cyclic cross ratio over four disjoint ordered root intervals are the exact alternating corners, by separate monotonicity. The new rational acceptance rule for each four-subset is
\[
 r\in(13197/8197,324/199)\ \cup\ (324/125,13197/5000).
\]
These intervals are exchanged by the cyclic complement map \(r\mapsto r/(r-1)\), and the larger ratios lie in \((2.592,2.6394)\).

The cover starts at all of \([0,11/50]\), checks the cofactor and degree-five leading coefficient, certifies five separated root intervals and all five quartet ratio bounds, and splits a \(\tau\) interval whenever any check fails. Exact integer/rational operations only. The independently runnable source completed with PASS exact one-dimensional angle envelope 4837 15, meaning 4837 certified intervals and maximum dyadic depth 15. It requires Python 3 + SymPy and the standard library. This result is an exact numerical envelope, not a Lean claim.
