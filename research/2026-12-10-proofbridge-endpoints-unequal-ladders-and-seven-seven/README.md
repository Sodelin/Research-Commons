# Isolated central-angle endpoints, unequal-cycle ladders, and weighted 7:7 profiles

Nolan Downard and Dot, December 10, 2026. This packet follows [the weighted 6:7 closure and unequal one-extra theorem](https://github.com/Sodelin/Research-Commons/blob/2f3ceda3b5889dd098581bdc4ce39b018b1f9648/research/2026-12-10-proofbridge-weighted-six-seven-closure-and-unequal-cycles/README.md).

## Both endpoints of the precise central angle interval

The [central-reference cutoff theorem](https://github.com/Sodelin/Research-Commons/blob/aa0f33d0aa326def8952d17999bd2fc783ab2dbc/research/2026-12-10-proofbridge-integer-midpoint-angle-cutoffs-and-weighted-D/central-exact-angle-cutoff.md) has a closed extra angle interval on which seven is the sharp worst-reference order for unrestricted nearby strict hexagons. This packet isolates **both** endpoints:

- [Lower endpoint](exact-lower-angle.md): the previously identified diagonal candidate really is the global minimum, achieved only on the indicated sorted shape and deletion branch. Its radical is approximately \(2.59220002856\).
- [Upper endpoint](exact-upper-angle.md): a unique sorted nonreflective stationary configuration, isolated by rational polynomial equations and inequalities, with \(2.63932159726<H_*<2.63932159728\). No expanded univariate minimum polynomial is claimed. The corrected replay covers both exterior intervals and the entire closed central interval; the stationary check is separate.

The worst-reference cutoff remains six outside the closed interval, except at the three classical ratios \(2,3,4\) where even full profiles can be ambiguous. These statements do not say every individual shape has that worst-case cutoff. See [the exact replay instructions](VERIFICATION.md).

## Unequal adjacent offsets: an all-\(k\) construction and exact two-extra ranges

For the normalized triple \(0,1,b+1\), \(b\ge2\), let \(R=\max|t-1|\), assume \(R\ge b+2\), and let \(F\) be the one-extra multiplicity frontier specified by \(\psi(u)=bu-(b-1)\lceil u/2\rceil\le R-1\). The [all-\(b\) ladder](adjacent-all-b-ladder.md) proves the upper bound
\[
 N\le (b+1)m+\left\lceil\frac{m-1}{F-1}\right\rceil.
\]
Either extreme sign suffices for the witnesses. Combining with the prior one-extra lower bound gives **exactly two** extras for \(F<m\le2F-1\). It does not exclude two extras above this band, or establish optimality for \(k\ge3\).

For \(b=2\) the [separate exact results](asymmetric-two-extra.md) give the complete two-extra frontier at radii four through seven, the radius-three submenu criterion, and an all-length radius-two formula or impossibility depending on the menu. These do not extend to arbitrary reduced gaps.

## Weighted \(7{:}7\) with one seven-line view

On Gardner's fixed menu, [line counts \(7,6,6,6\)](seven-seven/7666.md) and [\(7,6,6,5\)](seven-seven/7665.md) are impossible **under one-sided convex separation**: the convex hull of one sign must contain no opposite center. The proof combines hand tier reductions, exact incidence and rank checks, and the earlier equal-weight and virtual-view results. This does not settle other \(7{:}7\) profiles or other menus.

An explicit, genuinely **unseparated** \(7,6,6,6\) switch is included. The [Lean witness](SevenSevenWitness.lean) checks that all four weighted profiles agree at its fourteen distinct centers, and verifies the exact affine combinations placing each heavy center on an opposite hull edge. The theorem's separation condition cannot simply be omitted.

For context, [Gardner–McMullen](https://doi.org/10.1112/jlms/s2-21.1.171) and [Dulio et al.](https://doi.org/10.1016/j.aam.2007.06.001) concern full-profile determination or stability; the endpoint result here is for local finite directional moments. No priority claim is made about classical full-profile obstructions.
